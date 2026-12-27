"""Exact tests for lean-two-inequalities/CheckActivity.lean (standard library only).
Brute force on small systems, and the tree with three labels per row by its recursion."""
from fractions import Fraction as F
import itertools, math, random
random.seed(27)
def count(rows, mass, adj, z, A, off=frozenset()):
    tot = F(0)
    for ch in itertools.product(*[[None]+rows[r] for r in A]):
        pick = [c for c in ch if c is not None]
        if any((a, b) in adj for a, b in itertools.combinations(pick, 2)): continue
        w = F(1)
        for r, c in zip(A, ch): w *= z[r] if c is None else (0 if c in off else mass[c])
        tot += w
    return tot
def system(n, k):
    """n rows of 2k labels of mass 1/k, random conflicts of degree at most k"""
    rows = [[(r, i) for i in range(2*k)] for r in range(n)]
    V = [v for r in rows for v in r]; mass = {v: F(1, k) for v in V}
    deg = dict.fromkeys(V, 0); adj = set()
    P = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]; random.shuffle(P)
    for u, v in P:
        if deg[u] < k and deg[v] < k and random.random() < .9:
            adj |= {(u, v), (v, u)}; deg[u] += 1; deg[v] += 1
    return rows, mass, adj
checked = strict = 0
for p in (F(1, 2), F(1), F(5, 4), F(13, 10)):          # t = p(1+p), at most 2.99
    t = p*(1+p); assert p*(1+p)/(1+2*p) < math.log(1+p)
    for n, k in ((1, 2), (2, 2), (3, 2), (2, 3), (4, 1), (3, 1)):
        for _ in range(4):
            rows, mass, adj = system(n, k); V = [v for r in rows for v in r]; A = range(n)
            z = [1/t]*n; Q = count(rows, mass, adj, z, A)
            assert Q*t**n > (1+p)**(2*n)
            for i in A:                                    # occupancy > 1 - 1/(1+2p)
                assert Q > (1+2*p)/t*count(rows, mass, adj, z, [r for r in A if r != i])
            for _ in range(4):                             # marks, full and with deficits
                S = frozenset(random.sample(V, k))
                assert Q < (1+p)*count(rows, mass, adj, z, A, S); strict += 1
                dead = frozenset(random.sample(V, random.randrange(len(V)))); T = S-dead
                m2 = {v: F(0) if v in dead else mass[v] for v in V}
                z2 = [1/t+(2-sum(m2[v] for v in rows[r]))/(1+p) for r in A]
                assert count(rows, m2, adj, z2, A) <= (1+p)*count(rows, m2, adj, z2, A, T)
                checked += 1
print("marks:", strict, "full strict,", checked, "with deficits")
# above the threshold: t = 31/10, 64 children, depth 8
def root_occ(t, q, n):
    z = 1/t; X = F(1)
    for _ in range(n): X = 1+1/(z+1/X)
    Y = (1+F(1, q)/(z+(2-F(1, q))/X))**q
    return 1-z/(z+2/Y)
o = root_occ(F(31, 10), 64, 8); v = 1-1/math.sqrt(1+4*3.1)
print("t=3.1 root", float(o), "ring", v); assert float(o) < v
o = root_occ(F(3), 64, 8); assert float(o) > 1-1/math.sqrt(13)
print("ok")
