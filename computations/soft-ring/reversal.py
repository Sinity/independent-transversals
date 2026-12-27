"""The ratio to the ring can decrease near u = 1 (Theorem 3 of paper/soft-ring.pdf).

Builds the graph with d = 4 and 456 rows, checks all degrees, and counts the choices
with zero and with one conflict exactly (pairs are integer polynomials modulo z^2,
z = 1-u). A second graph has d = 2 and 1540 rows.
"""
from fractions import Fraction as Q
from math import comb


def times(x, y):
    return x[0]*y[0], x[0]*y[1]+x[1]*y[0]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def audit(d, m, c):
    assert d % 2 == 0 and m >= 2 and c >= 2
    labels, left, right = range(2*d), range(d), range(d, 2*d)
    degrees, blocks = [], {}

    def row():
        degrees.append([0]*(2*d))
        return len(degrees)-1

    def link(i, j, pairs):
        assert i != j and (i, j) not in blocks and (j, i) not in blocks
        blocks[i, j] = set()
        for x, y in pairs:
            assert (x, y) not in blocks[i, j]
            degrees[i][x] += 1
            degrees[j][y] += 1
            blocks[i, j].add((x, y))

    def rectangle(i, j, a, b):
        link(i, j, ((x, y) for x in a for y in b))

    def path(size):
        p = [row() for _ in range(size)]
        for i, j in zip(p, p[1:]):
            rectangle(i, j, right, left)
        return p

    def branch(end, half):
        h, p = row(), path(m)
        rectangle(end, h, half, [0])
        rectangle(h, p[0], range(1, d+1), left)
        rectangle(h, p[-1], range(d+1, 2*d), right)
        return h, p

    main = path(c)
    sides = []
    for end, half in [(main[0], left), (main[-1], right)]:
        side = []
        for _ in range(d//2):
            h, p = branch(end, half)
            g, q = branch(end, half)
            link(p[-1], q[-1], ((x, x) for x in right))
            side.append((h, p, g, q))
        sides.append(side)
    n = len(degrees)
    assert n == c+2*d*(1+m)
    assert all(t == d for row_deg in degrees for t in row_deg)
    used = set()

    def charge(v, i, j, x, y):
        used.add((i, j))
        return (0, v[0]) if (x, y) in blocks[i, j] else v

    def propagate(vec, p):
        for i, j in zip(p, p[1:]):
            new = [(0, 0)]*len(labels)
            for x in labels:
                for y in labels:
                    new[y] = add(new[y], charge(vec[x], i, j, x, y))
            vec = new
        return vec

    def branch_vector(end, a, h, p):
        result = [(0, 0)]*len(labels)
        for t in labels:
            base = charge((1, 0), end, h, a, t)
            vec = propagate([charge(base, h, p[0], t, x) for x in labels], p)
            for y in labels:
                result[y] = add(result[y], charge(vec[y], h, p[-1], t, y))
        return result

    def boundary(end, side):
        # The only links from the endpoint are constant on each of its halves.
        def evaluate(a):
            result = (1, 0)
            for h, p, g, q in side:
                v = branch_vector(end, a, h, p)
                w = branch_vector(end, a, g, q)
                pair = (0, 0)
                for x in labels:
                    for y in labels:
                        pair = add(pair, charge(times(v[x], w[y]), p[-1], q[-1], x, y))
                result = times(result, pair)
            return result
        for h, _, g, _ in side:
            for j in (h, g):
                for a in labels:
                    for t in labels:
                        assert ((a, t) in blocks[end, j]) == ((a//d*d, t) in blocks[end, j])
        return [evaluate(0)]*d + [evaluate(d)]*d

    v = propagate(boundary(main[0], sides[0]), main)
    w = boundary(main[-1], sides[1])
    N0, N1 = (0, 0)
    for x in labels:
        N0, N1 = add((N0, N1), times(v[x], w[x]))
    assert used == set(blocks)

    blocked = d**(d*m)*((2*d-1)**2-d)**(d//2)
    free = d**(d*m)*((2*d+m)**2-Q((d+m)**2, d))**(d//2)
    assert N0 == d**c * (2*free*blocked+(c-1)*blocked**2)
    assert N1 >= d**c * (c-1)*free**2
    M = comb(n, 2)
    lower = Q(c-1)*free**2/(2*free*blocked+(c-1)*blocked**2)
    assert lower/(1+lower*Q(1, 10**9)) > M
    print((d, m, c), "n", n, "edges", sum(map(len, blocks.values())),
          "M", M, "floor lower", lower//1, "floor N1/N0", N1//N0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    audit(4, 43, 104)
    audit(2, 256, 512)
