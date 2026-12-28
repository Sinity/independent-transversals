"""Exact checks for Section 12 of "Independent transversals with few agreements".  Python 3, standard library only.

1. The recursion for the tree of rows, against a list of all transversals of small trees.
2. A graph with 325 rows in which a random transversal, weighted by theta^(agreements with a fixed
   transversal X), agrees with X in more than n*theta/(theta+d-1) rows on average.
"""
from fractions import Fraction as F
from itertools import product


# ---- 1. the tree ----------------------------------------------------------------------------
def step(q, r):
    return (2 * q - 1) * (r / (1 + r)) ** q


def tree_ratio(q, levels, root):
    """(transversals with the top row off A) / (with it on A), by listing all types of transversals.

    A row has the part A (type P) and P pieces (types 0..P-1), every one of d/q labels, where
    P = 2q-1. If `root` is set, the top row has a single label a in place of A, and P = 2q pieces.
    Weights are in units of d; the label a has weight 1 in units of one label."""
    rows = []

    def make(level, top):
        i = len(rows)
        rows.append(None)
        pieces = 2 * q if top else 2 * q - 1
        rows[i] = (pieces, [make(level - 1, False) for _ in range(pieces)] if level else [])
        return i

    make(levels, root)
    for pieces, children in rows:
        if children:                      # piece p is joined to part A of child c if (p-c) mod P < q
            for x in range(pieces):
                assert sum((x - c) % pieces < q for c in range(pieces)) == q
                assert sum((p - x) % pieces < q for p in range(pieces)) == q
    on = off = F(0)
    for t in product(*[range(pieces + 1) for pieces, _ in rows]):
        conflict = any(
            children and t[i] < pieces
            and any(t[children[c]] == rows[children[c]][0] and (t[i] - c) % pieces < q
                    for c in range(pieces))
            for i, (pieces, children) in enumerate(rows))
        if conflict:
            continue
        if t[0] == rows[0][0]:
            on += F(1, q) ** (len(rows) - (1 if root else 0))
        else:
            off += F(1, q) ** len(rows)
    return off / on


# ---- 2. 325 rows ----------------------------------------------------------------------------
# Root: the label a without conflicts, and four pieces of d/2 labels (one of them one label short).
# Four children: part A of d/2 labels, parts B0 (d labels) and B1 (d/2 labels). Part A of child c is
# joined to the pieces c and c+1 mod 4. Below every child two paths of m rows, each row two halves A, B
# of d labels; part Bk of the child is joined to half A of the first row of path k, and half B of a row
# to half A of the next row.
# X: a in the root, A in the children, A in the first m-h rows of every path, B in the last h rows.
def mean_agreement(m, h, d, theta):
    """The weighted mean of the number of agreements with X, and n. Pairs are (weight, weight*agreements)."""
    one = theta / (d - 1 + theta)         # mean agreement in a half with a label of X, d labels

    def path():
        total = [F(0), F(0)]
        for i in range(m + 1):            # B in the last i rows, A in the others
            agree = min(i, h) + (m - max(i, h))
            w = (d - 1 + theta) ** agree * F(d) ** (m - agree)
            pair = (w, w * agree * one)
            total[0] += pair[0]
            total[1] += pair[1]
        return tuple(total), pair         # all transversals of the path; those with B in the first row

    mul = lambda x, y: (x[0] * y[0], x[0] * y[1] + x[1] * y[0])
    add = lambda x, y: (x[0] + y[0], x[1] + y[1])
    scale = lambda k, x: (k * x[0], k * x[1])
    square = lambda x: mul(x, x)
    everything, free = path()
    half = F(d, 2)
    on = mul((half - 1 + theta, theta), square(everything))
    off = add(scale(F(d), mul(free, everything)), scale(half, mul(everything, free)))
    child = add(on, off)
    total = mul((theta, theta), square(square(child)))
    total = add(total, scale(F(2 * d - 1), mul(square(off), square(child))))
    return total[1] / total[0], 5 + 8 * m


def mean_agreement_labels(m, h, d, theta):
    """The same number from the labels and edges of the graph itself. Checks all degrees."""
    half = d // 2
    rows = [("root",)] + [("child", c) for c in range(4)]
    rows += [("path", c, k, j) for c in range(4) for k in range(2) for j in range(m)]

    def labels(row):
        if row[0] == "root":
            return [("a", 0)] + [(p, x) for p in range(4) for x in range(half - (p == 0))]
        if row[0] == "child":
            return [("A", x) for x in range(half)] + [("B0", x) for x in range(d)] \
                + [("B1", x) for x in range(half)]
        return [(s, x) for s in "AB" for x in range(d)]

    def below(row, u, other, v):          # is label u of `row` joined to label v of the lower row `other`?
        if row[0] == "root" and other[0] == "child":
            return u[0] != "a" and v[0] == "A" and (u[0] - other[1]) % 4 < 2
        if row[0] == "child" and other[0] == "path":
            return other[1] == row[1] and other[3] == 0 and v[0] == "A" and u[0] == "B%d" % other[2]
        if row[0] == "path" and other[0] == "path":
            return row[1:3] == other[1:3] and other[3] == row[3] + 1 and u[0] == "B" and v[0] == "A"
        return False

    n = len(rows)
    lab = [labels(row) for row in rows]
    joined = lambda i, u, j, v: below(rows[i], u, rows[j], v) or below(rows[j], v, rows[i], u)
    for i in range(n):
        assert len(lab[i]) == 2 * d
        for u in lab[i]:
            assert sum(joined(i, u, j, v) for j in range(n) if j != i for v in lab[j]) <= d
    x = [("a", 0)] + [("A", 0)] * 4 + [("A" if j < m - h else "B", 0)
                                       for c in range(4) for k in range(2) for j in range(m)]
    assert not any(joined(i, x[i], j, x[j]) for i in range(n) for j in range(i))
    children = [[j for j in range(1, n) if j > i and any(
        below(rows[i], u, rows[j], v) for u in lab[i] for v in lab[j])] for i in range(n)]
    assert sorted(j for c in children for j in c) == list(range(1, n))      # the rows form a tree

    def sub(i):                           # for every label of row i: the pair for the rows below it
        lower = [(j, sub(j)) for j in children[i]]
        out = []
        for u in lab[i]:
            w, a = (theta, theta) if u == x[i] else (F(1), F(0))
            for j, t in lower:
                free = [p for v, p in zip(lab[j], t) if not joined(i, u, j, v)]
                s, s1 = sum(p[0] for p in free), sum(p[1] for p in free)
                w, a = w * s, w * s1 + a * s
            out.append((w, a))
        return out

    top = sub(0)
    return sum(p[1] for p in top) / sum(p[0] for p in top), n


if __name__ == "__main__":
    for q in (2, 3):
        assert tree_ratio(q, 0, False) == 2 * q - 1
        assert tree_ratio(q, 1, False) == step(q, F(2 * q - 1))
    # root with label a: off/on = 2q * (1/q) * rho^q in units of d
    assert tree_ratio(2, 1, True) == 2 * (F(3) / 4) ** 2
    print("tree: the recursion agrees with the list of all transversals")
    for m, h, d in ((1, 0, 2), (2, 1, 2), (3, 1, 4), (4, 2, 4)):
        for theta in (F(1), F(5, 2), F(40)):
            assert mean_agreement_labels(m, h, d, theta) == mean_agreement(m, h, d, theta)
    print("325 rows: the formula agrees with the graph on four small cases; all degrees are at most d")
    d = 10 ** 6
    theta = F(d, 2 ** 16)
    for m, h, low in ((40, 20, F(101, 100)), (80, 40, F(128, 100))):
        a, n = mean_agreement(m, h, d, theta)
        ratio = a * (theta + d - 1) / (n * theta)
        assert ratio > low
        print("rows %d, d = 10^6, theta = d/2^16: mean agreement / (n theta/(theta+d-1)) = %.5f > %s"
              % (n, float(ratio), low))
