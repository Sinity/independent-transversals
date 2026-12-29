"""Exact examples for Boundary queries for weighted independent transversals.

Run python3 -IBS check.py. Leaf i (numbered from zero here) has mask 1 << i.
The planner uses visible data only. The baseline enumerates all masks and
assignments and checks ranks by square minors, independently of elimination.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def basis(rows):
    """Keep the original keyed rows selected by exact elimination."""
    pivots, kept = {}, {}
    for key, row in rows.items():
        w = tuple(map(Q, row))
        for j, p in pivots.items():
            w = tuple(x - w[j] * y for x, y in zip(w, p))
        if any(w):
            j = next(i for i, x in enumerate(w) if x)
            pivots[j] = tuple(x / w[j] for x in w)
            kept[key] = row
    return kept


def times(u, v):
    return tuple(x * y for x, y in zip(u, v))


def compile_masks(base, factors, signatures, free):
    """Section 6. Return representative masks at each split and paid masks."""
    probes = {(0, s): tuple(int(t == s) for t in signatures)
              for s in dict.fromkeys(signatures)}
    backward = [probes]
    for i, v in reversed(list(enumerate(factors))):
        extensions = {(t | (1 << i), s): times(w, v)
                      for (t, s), w in probes.items()}
        probes = basis(probes | extensions)
        backward.append(probes)

    def evaluate(row, columns):
        return tuple(sum(times(row, w)) for w in columns.values())

    candidates, levels = {0: base}, []
    for i, columns in enumerate(reversed(backward)):
        selected = basis({k: evaluate(w, columns) for k, w in candidates.items()})
        levels.append(tuple(selected))
        if i < len(factors):
            keep = {k: candidates[k] for k in selected}
            candidates = keep | {k | (1 << i): times(w, factors[i])
                                 for k, w in keep.items()}

    known = {}
    for k in free:
        row = base
        for i, v in enumerate(factors):
            if k & (1 << i):
                row = times(row, v)
        known[k] = evaluate(row, backward[0])
    paid = tuple(k for k in basis(known | selected) if k not in known)
    return levels, paid


def rank(rows):
    """Exhaustive minor test for these tiny tables only."""
    if not rows:
        return 0
    for k in range(min(len(rows), len(rows[0])), 0, -1):
        for sub in combinations(rows, k):
            for cols in combinations(range(len(rows[0])), k):
                det = 0
                for p in permutations(cols):
                    parity = sum(x > y for x, y in combinations(p, 2)) % 2
                    det += (-1)**parity * prod(r[j] for r, j in zip(sub, p))
                if det:
                    return k
    return 0


def class_example():
    rows = [[2] * 4] + [[4 - int(i == j) for j in range(4)] for i in range(4)]
    costs = []
    for classes in ("abcd", "aabb", "aaaa"):
        table = [[sum(x for x, t in zip(row, classes) if t == s)
                  for s in sorted(set(classes))] for row in rows]
        costs.append(rank(table) - rank(table[:1]))
    assert costs == [3, 1, 0]
    print("Class promises, additional calls:", costs)


def three_leaves():
    # Masses in quarter units. Each positive load is one distinct label.
    loads = [(4, 0, 2, 2), (0, 4, 0, 0), (0, 0, 1, 0)]
    hidden = (0, 0, 1, 2)
    assert all(sum(col) <= 4 for col in zip(*loads, hidden))
    sig = tuple(i if sum(col) < 4 else None for i, col in enumerate(zip(*loads)))
    assert sig == (None, None, 2, 3)
    factors = [tuple(Q(8-x, 4) for x in row) for row in loads]
    base = (Q(1, 2),) * 4
    levels, paid = compile_masks(base, factors, sig, [0])
    assert paid == (2, 4)

    def enumerate_rows(rows):
        choices = []
        for row in rows:
            assert sum(row) <= 8
            labels = [(j, x) for j, x in enumerate(row) if x]
            if sum(row) < 8:
                labels.append((None, 8-sum(row)))
            choices.append(labels)
        return tuple(sum((Q(1, 2) * prod(Q(x, 4) for _, x in t)
                          for t in product(*choices) if all(j != c for j, _ in t)), Q(0))
                     for c in range(4))

    full, projected, answers = [], [], []
    for k in range(8):
        rows = [row for i, row in enumerate(loads) if k & (1 << i)]
        a, b, c, d = enumerate_rows(rows)
        full.append((a, b, c, d))
        projected.append((a+b, c, d))
        answers.append(sum(enumerate_rows(rows + [hidden])))
    ranks = []
    for i, kept in enumerate(levels):
        h = [sum((projected[s+t] for t in range(0, 8, 1 << i)), ())
             for s in range(1 << i)]
        assert rank(h) == len(kept) == rank([h[k] for k in kept])
        ranks.append((rank(projected[:1 << i]), len(kept), rank(full[:1 << i])))
    assert ranks == [(1, 1, 1), (1, 2, 2), (2, 2, 3), (3, 3, 4)]
    for free in ([0], [1, 7], [0, 1, 2, 4], []):
        _, plan = compile_masks(base, factors, sig, free)
        rows = [projected[k] for k in free]
        assert rank(rows) + len(plan) == rank(rows + [projected[k] for k in plan]) == 3
    for table in (answers, *zip(*projected)):
        x, y, z = (table[k] for k in (0, *paid))
        pair = 2*y + 2*z - 4*x
        assert list(table) == [x, 3*x/2, y, 2*y-x, z, 3*z/2, pair, 2*pair-z]
    assert tuple(projected[3][j] - 3*projected[2][j]/2 for j in range(3)) == (-Q(1, 4), 0, 0)
    print("Projected, continuation, full ranks by split:", ranks)
    print("Free mask 0, paid masks", paid, "verified all eight entries.")


def stars():
    for other, expected in ((0, 1464), (1, 1440)):
        counts = []
        for mask in range(4):
            halves = [h for i, h in enumerate((0, other)) if mask & (1 << i)]
            counts.append(sum(all(x >= 2 or p // 6 != h for x, h in zip(t, halves))
                              for p in range(12) for t in product(range(12), repeat=len(halves))))
        assert counts == [12, 132, 132, expected]
        print("Complementary halves:" if other else "Same half:", counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    class_example()
    three_leaves()
    stars()
