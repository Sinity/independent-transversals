"""row_ring_eq_iff by brute force, straight from the published definitions, exact arithmetic.

Rows of 2d vertices with mass 1/d, cross degree at most d. For t = 3/4, 2, 45/16 the root sqrt(1+4t) = 2, 3, 7/2 is
rational; r = (sqrt(1+4t)-1)/(sqrt(1+4t)+1) is 1/3, 1/2, 5/9, so both ranges of the proof occur. For every row the
probability of use is compared with that of the ring. Equality must hold for all rows of one ring of
all rows, and for no row of any other graph. Same graphs as graphs_total.py.
"""
import random
from fractions import Fraction as F
from itertools import combinations, permutations, product


def is_ring(n, d, adj):
    halves = [set(c) for c in combinations(range(2 * d), d)]
    if any(len(a) != d for a in adj.values()):
        return False  # in a ring every vertex has exactly d neighbours in other rows
    for o in permutations(range(1, n)):
        r = (0,) + o
        for first in product(halves, repeat=n):
            ok = True
            for k in range(n):
                for a in range(2 * d):
                    if a in first[k]:
                        want = {(r[k - 1], b) for b in range(2 * d) if b not in first[k - 1]}
                    else:
                        j = (k + 1) % n
                        want = {(r[j], b) for b in first[j]}
                    ok = ok and adj[r[k], a] == want
            if ok:
                return True
    return False


def make(n, d, edges):
    adj = {(r, a): set() for r in range(n) for a in range(2 * d)}
    for p, q in edges:
        adj[p].add(q)
        adj[q].add(p)
    return adj


def matchings(vs):
    if not vs:
        yield []
        return
    p, rest = vs[0], vs[1:]
    yield from matchings(rest)
    for i, q in enumerate(rest):
        if q[0] != p[0]:
            for m in matchings(rest[:i] + rest[i + 1:]):
                yield [(p, q)] + m


ROOTS = [F(2), F(3), F(7, 2)]


def value(n, q):
    p = (1 + q) / 2
    a, b = p ** (2 * n), (p - 1) ** (2 * n)
    return 1 - (a - b) / (a + b) / q


def check(n, d, adj):
    # number of choices by size, all and with row i used
    tot, use = [0] * (n + 1), [[0] * (n + 1) for _ in range(n)]
    for x in product(range(2 * d + 1), repeat=n):
        v = [(r, a) for r, a in enumerate(x) if a < 2 * d]
        if all(q not in adj[p] for p, q in combinations(v, 2)):
            tot[len(v)] += 1
            for r, _ in v:
                use[r][len(v)] += 1
    ring = is_ring(n, d, adj)
    for q in ROOTS:
        w = (q * q - 1) / 4 / d
        z = sum(c * w ** k for k, c in enumerate(tot))
        for u in use:
            p = sum(c * w ** k for k, c in enumerate(u)) / z
            assert p >= value(n, q) and (p == value(n, q)) == ring, (n, d, adj, q)
    return ring


for n in (3, 4):
    res = [check(n, 1, make(n, 1, m)) for m in matchings([(r, a) for r in range(n) for a in range(2)])]
    print(f"n={n} d=1: all {len(res)} graphs, {sum(res)} rings")

rng, res, n, d = random.Random(1), [], 3, 2
for _ in range(20):
    f = [rng.sample(range(4), 4) for _ in range(n)]
    e = [((k, a), ((k + 1) % n, b)) for k in range(n) for a in f[k][2:] for b in f[(k + 1) % n][:2]]
    res.append(check(n, d, make(n, d, e)))
    assert res[-1]
    res.append(check(n, d, make(n, d, e[1:])))
pairs = [(p, q) for p, q in combinations([(r, a) for r in range(n) for a in range(4)], 2) if p[0] != q[0]]
for _ in range(400):
    rng.shuffle(pairs)
    adj = make(n, d, [])
    for p, q in pairs:
        if len(adj[p]) < d and len(adj[q]) < d:
            adj[p].add(q)
            adj[q].add(p)
    res.append(check(n, d, adj))
print(f"n=3 d=2: {len(res)} graphs, {sum(res)} rings")
