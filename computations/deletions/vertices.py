"""Exact vertex enumerations for Section 3 of the paper on deleting one of seven rows. Standard library only.

1. Table 1: the two polytopes in Case 3, and the three functions (3.1) at their vertices.
2. The polyhedron of all z_1 <= ... <= z_7 with the seven inequalities of Theorem 2.1. It has 29 vertices, the sum of
   the reciprocals is at most 1 at each of them, and it is 1 at the four vectors of Theorem 1.2 only.
"""
from fractions import Fraction as Q
from itertools import combinations

def solve(rows):
    """The unique solution of a square system (coefficients, right side), or None."""
    M = [list(map(Q, r)) for r in rows]
    n = len(M)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i]), None)
        if p is None:
            return None
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for r in range(n):
            if r != i and M[r][i]:
                c = M[r][i]
                M[r] = [x - c * y for x, y in zip(M[r], M[i])]
    return tuple(r[n] for r in M)

def vertices(constraints):
    """Vertices of the polyhedron of all v with u.v >= t, for (*u, t) in constraints."""
    n = len(constraints[0]) - 1
    found = set()
    for chosen in combinations(constraints, n):
        v = solve(chosen)
        if v and all(sum(u * x for u, x in zip(c, v)) >= c[n] for c in constraints):
            found.add(v)
    return sorted(found)

def table():
    base = [(1, 0, 0, 2), (-1, 1, 0, 0), (0, -1, 1, 0), (4, 1, 0, 20), (1, 1, 1, 18)]
    # S = 60 - 4a - b for a <= 6, S = 42 - a - b for a >= 6; the last constraint is 4c <= S
    parts = [("a <= 6", (60, -4, -1), [(-1, 0, 0, -6), (-4, -1, -4, -60)]),
             ("6 <= a <= 7", (42, -1, -1), [(1, 0, 0, 6), (-1, 0, 0, -7), (-1, -1, -4, -42)])]
    for name, s, more in parts:
        print("Table 1,", name)
        for a, b, c in vertices(base + more):
            S = s[0] + s[1] * a + s[2] * b
            h = 1 / a + 1 / b
            values = h + 3 / c + 2 / (S - 3 * c), h + 2 / c + 6 / (S - 2 * c), h + 1 / c + 12 / (S - c)
            assert max(values) <= 1
            print("   vertex", *map(str, (a, b, c)), " values", *map(str, values))

def equality():
    order = [tuple(-int(j == i) + int(j == i + 1) for j in range(7)) + (0,) for i in range(6)]
    bounds = [(1, 0, 0, 0, 0, 0, 0, 2), (4, 1, 0, 0, 0, 0, 0, 20), (1, 1, 1, 0, 0, 0, 0, 18), (1, 1, 1, 1, 0, 0, 0, 26),
              (1, 1, 1, 1, 1, 1, 0, 42), (4, 1, 1, 1, 1, 1, 0, 60), (5, 1, 1, 1, 1, 1, 1, 74)]
    found = vertices(order + bounds)
    sums = {v: sum(1 / x for x in v) for v in found}
    best = [v for v in found if sums[v] == 1]
    print(len(found), "vertices for all seven inequalities, largest sum", max(sums.values()), "at")
    for v in best:
        print("   ", *map(str, v))
    assert len(found) == 29 and max(sums.values()) == 1
    assert best == [(2,) + (12,) * 6, (4,) * 2 + (10,) * 5, (6,) * 3 + (8,) * 4, (7,) * 7]

if __name__ == "__main__":
    table()
    equality()
