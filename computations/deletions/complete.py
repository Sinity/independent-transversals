"""Which linear inequalities would describe seven rows completely? Exact rational arithmetic.

Take z_1 <= ... <= z_7 with the eleven inequalities of Theorems 2.1 and 2.2 and the five of (5.1). The program lists the
vertices of this polyhedron. For each vertex v it finds a mean u of the four vectors of Theorem 1.2 with
v_1 + ... + v_k >= u_1 + ... + u_k for all k. By summation by parts sum c_k v_k >= sum c_k u_k for all
c_1 >= ... >= c_7 >= 0. So sum c_k z_k is at least its smallest value at the four vectors.
"""

from fractions import Fraction as F
from itertools import accumulate, combinations

PROVED = [
    ((1, 0, 0, 0, 0, 0, 0), 2), ((4, 1, 0, 0, 0, 0, 0), 20), ((1, 1, 1, 0, 0, 0, 0), 18),
    ((1, 1, 1, 1, 1, 1, 0), 42), ((4, 1, 1, 1, 1, 1, 0), 60), ((5, 1, 1, 1, 1, 1, 1), 74),
    ((1, 1, 1, 1, 0, 0, 0), 26), ((1, 1, 1, 1, 1, 0, 0), 34), ((2, 1, 1, 1, 1, 1, 1), 56),
    ((9, 1, 1, 1, 1, 1, 1), 90), ((8, 1, 1, 1, 1, 1, 0), 76),
]
OPEN = [
    ((2, 1, 1, 1, 0, 0, 0), 32), ((3, 1, 1, 1, 1, 0, 0), 46), ((5, 1, 1, 0, 0, 0, 0), 34),
    ((6, 1, 1, 1, 0, 0, 0), 48), ((7, 1, 1, 1, 1, 0, 0), 62),
]
EXTREME = [(7,) * 7, (6,) * 3 + (8,) * 4, (4,) * 2 + (10,) * 5, (2,) + (12,) * 6]


def reduce(row, basis):
    """Subtract the rows of an echelon basis, given as pairs (pivot, row)."""
    for p, b in basis:
        if row[p]:
            f = row[p]
            row = [x - f * y for x, y in zip(row, b)]
    return row


def vertices(system, n):
    """All points where n independent inequalities a.z >= t are equalities and the others hold."""
    rows = [[F(x) for x in (*a, t)] for a, t in system]
    found = set()

    def extend(start, basis):
        if len(basis) == n:
            z = [F(0)] * n
            for p, b in reversed(basis):
                z[p] = b[n] - sum(b[j] * z[j] for j in range(n) if j != p)
            if all(sum(x * y for x, y in zip(a, z)) >= t for a, t in system):
                found.add(tuple(z))
            return
        for i in range(start, len(rows) - (n - len(basis)) + 1):
            row = reduce(rows[i], basis)
            p = next((j for j in range(n) if row[j]), None)
            if p is not None:
                extend(i + 1, basis + [(p, [x / row[p] for x in row])])

    extend(0, [])
    return found


def below(v):
    """A mean of the four vectors whose partial sums are at most those of v, or None."""
    s = list(accumulate(v))
    e = [list(accumulate(u)) for u in EXTREME]
    # unknowns are the first three coefficients; the fourth is 1 minus their sum
    system = [((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0), ((-1, -1, -1), -1)]
    system += [(tuple(e[3][k] - e[i][k] for i in range(3)), e[3][k] - s[k]) for k in range(7)]
    return min(vertices(system, 3), default=None)


def main():
    order = [(tuple((j == i + 1) - (j == i) for j in range(7)), 0) for i in range(6)]
    for a, t in PROVED + OPEN:
        assert min(sum(x * y for x, y in zip(a, u)) for u in EXTREME) == t       # each one is sharp
    good = vertices(PROVED + OPEN + order, 7)
    assert all(below(v) is not None for v in good)
    print("16 inequalities:", len(good), "vertices, all above means of the four vectors")
    for i, (a, t) in enumerate(OPEN):
        fewer = PROVED + OPEN[:i] + OPEN[i + 1:] + order
        assert any(below(v) is None for v in vertices(fewer, 7))
    print("none of the five can be omitted")


if __name__ == "__main__":
    main()
