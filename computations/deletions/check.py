"""Exact check of the certificates for linear inequalities between the numbers Z_r.

python3 check.py            all certificates
python3 check.py NAME...    some of them, for example 7-4100000

A certificate proves sum_i w_i Z_i >= target, where w_i is the weight of the group of row i. The program
starts with 2^k d (sum_i w_i P(one draw from each row except i, no conflict)) - target d P(no conflict),
k = n - 1 positions, d the denominator, subtracts the terms of the certificate, and tests that no
coefficient is negative. The terms are

  ["r", rows, conflicts, j, v]       v times (one more draw from row j, minus one more draw from row 0),
  ["s", rows, conflicts, [x], v]     v >= 0 times the factor s of the draw x,
  ["s", rows, conflicts, [x, y], v]  v >= 0 times the product of the factors s of the draws x and y.

rows is the list of the rows of the draws. Bit i of the number conflicts belongs to the i-th pair of draws in
different rows, in the order of the function pairs. The constant 1 in a factor s is expanded over one more draw
from a fixed row: row 0 if it is alone in its group, otherwise the row of the first draw. Every row would be
valid, but the coefficients depend on it. Standard library only.
"""

from collections import Counter
from functools import cache
from itertools import permutations, product
import json
from pathlib import Path
import sys


def require(test, detail):
    if not test:
        raise ValueError(detail)


@cache
def pairs(rows):
    return tuple((i, j) for j in range(len(rows)) for i in range(j) if rows[i] != rows[j])


def recode(old, new, order):
    """Bits of old, as individual powers of two in new; order maps old positions to new."""
    pos = {p: 1 << i for i, p in enumerate(pairs(new))}
    return [pos[tuple(sorted((order[x], order[y])))] for x, y in pairs(old)]


def lookup(bits):
    a = [0]
    for b in bits:
        a.extend([x | b for x in a])
    return a


def shape(colors, rows):
    # A vertex knows its row's group and its entire equivalence class.
    return tuple((colors[r], tuple(j for j, s in enumerate(rows) if s == r)) for r in rows)


def checker(groups, weights, target, file):
    n = sum(groups)
    k = n - 1
    colors = tuple(a for a, m in enumerate(groups) for _ in range(m))
    data = json.loads(file.read_text())
    require(
        data["groups"] == list(groups)
        and data["mass"] == list(weights)
        and data["target"] == target,
        "wrong objective",
    )
    d = data["denominator"]
    require(type(d) is int and d > 0, "denominator")

    # Distinct coordinates need not be independent. We merge only isomorphic events.
    @cache
    def orbits(rows):
        sig = shape(colors, rows)
        moves = []
        for perm in permutations(range(k)):
            if shape(colors, tuple(rows[i] for i in perm)) == sig:
                images = recode(rows, rows, perm)
                mid = len(images) // 2
                moves.append((lookup(images[:mid]), lookup(images[mid:]), mid))
        table = [-1] * (1 << len(pairs(rows)))
        for b in range(len(table)):
            if table[b] < 0:
                for lo, hi, mid in moves:
                    table[lo[b & ((1 << mid) - 1)] | hi[b >> mid]] = b
        return table

    @cache
    def coordinate(rows):
        # Normalize by first occurrence within ties, then enumerate the entire stabilizer.
        classes = sorted(set(rows), key=lambda j: (colors[j], -rows.count(j), rows.index(j)))
        representatives = Counter()
        new, order = [], [0] * k
        for r in classes:
            c = colors[r]
            newrow = sum(groups[:c]) + representatives[c]
            representatives[c] += 1
            for i, a in enumerate(rows):
                if a == r:
                    order[i] = len(new)
                    new.append(newrow)
        new = tuple(new)
        bits = recode(rows, new, order)
        split = len(bits) // 2
        lo, hi = lookup(bits[:split]), lookup(bits[split:])
        orbit = orbits(new)
        return lambda b: (new, orbit[lo[b & ((1 << split) - 1)] | hi[b >> split]])

    rest = Counter()
    # Target is sum_i w_i Z_i - target. Each weight is constant on its group.
    for i, c in enumerate(colors):
        require(weights[c] % groups[c] == 0, "nonintegral individual weight")
        rows = tuple(j for j in range(n) if j != i)
        rest[coordinate(rows)(0)] += (weights[c] // groups[c]) * d * (1 << k)
    rest[coordinate((0,) * k)(0)] -= target * d
    @cache
    def extensions(rows, j, x):
        # Use a fixed reference row for the unit term of each slack,
        # and -2 times the conflict indicator in EVERY row, including unused ones.
        new = rows + (j,)
        prefix = len(pairs(rows))
        extra = pairs(new)[prefix:]
        test = next((1 << i for i, (a, _) in enumerate(extra) if a == x), 0)
        terms = []
        for m in range(1 << len(extra)):
            refrow = 0 if groups[0] == 1 else rows[0]
            coeff = 1 if x is None else int(j == refrow) - 2 * int(bool(test & m))
            if coeff:
                terms.append((m << prefix, coeff))
        return new, terms

    def insert(rows, b, x, j, mult):
        new, terms = extensions(rows, j, x)
        key = coordinate(new)
        for mask, c in terms:
            rest[key(b | mask)] -= mult * c

    # Expand two factors successively. Auxiliary samples are always independent.
    single = Counter()
    counts = Counter()
    for kind, rr, b, args, v in data["terms"]:
        rows = tuple(rr)
        require(all(type(j) is int and 0 <= j < n for j in rows), "row")
        require(type(b) is int and 0 <= b < (1 << len(pairs(rows))), "mask")
        require(type(v) is int, "coefficient")
        if kind == "r":
            require(len(rows) == k - 1 and type(args) is int and 0 <= args < n, "row identity")
            insert(rows, b, None, args, v)
            insert(rows, b, None, 0, -v)
            counts[0] += 1
        else:
            require(
                kind == "s"
                and v >= 0
                and len(args) in (1, 2)
                and len(rows) + len(args) == k
                and all(type(i) is int and 0 <= i < len(rows) for i in args),
                "slack term",
            )
            counts[len(args)] += 1
            if len(args) == 1:
                single[rows, b, args[0]] += v
            else:
                x, y = args
                for j in range(n):
                    new, terms = extensions(rows, j, y)
                    for mask, c in terms:
                        single[new, b | mask, x] += c * v
    for (rows, b, x), v in single.items():
        if v:
            for j in range(n):
                insert(rows, b, x, j, v)
    bad = next(((p, v) for p, v in rest.items() if v < 0), None)
    require(bad is None, ("negative residual", bad))
    weight = [weights[c] // groups[c] for c in colors]
    print(file.stem, "OK: weights", *weight, "target", target, "| terms", *[counts[i] for i in range(3)])
    extensions.cache_clear()
    coordinate.cache_clear()
    orbits.cache_clear()


cases = [  # sizes of the groups of rows, total weight of each group, target
    ((1, 5), (1, 0), 2),
    ((3, 3), (3, 0), 16),
    ((2, 4), (0, 4), 24),
    ((1, 1, 4), (2, 0, 4), 36),
    ((1, 5), (3, 5), 48),
    ((1, 1, 4), (3, 1, 0), 16),
    ((1, 2, 3), (4, 2, 0), 28),
    ((1, 2, 3), (5, 0, 3), 40),
    ((1, 1, 4), (6, 0, 4), 52),
    ((1, 5), (7, 5), 64),
    ((1, 6), (1, 0), 2),
    ((1, 1, 5), (4, 1, 0), 20),
    ((3, 4), (3, 0), 18),
    ((1, 6), (0, 6), 42),
    ((1, 5, 1), (4, 5, 0), 60),
    ((1, 6), (5, 6), 74),
    ((4, 3), (4, 0), 26),
    ((5, 2), (5, 0), 34),
    ((1, 6), (2, 6), 56),
    ((1, 6), (9, 6), 90),
    ((1, 5, 1), (8, 5, 0), 76),
    ((8,), (8,), 64),
]


def main():
    here = Path(__file__).parent / "certificates"
    names = {}
    for g, w, b in cases:
        names[str(sum(g)) + "-" + "".join(str(a // m) * m for a, m in zip(w, g))] = (g, w, b)
    for name in sys.argv[1:] or names:
        checker(*names[name], here / (name + ".json"))


if __name__ == "__main__":
    main()
