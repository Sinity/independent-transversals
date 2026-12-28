#!/usr/bin/env python3
"""Checks for "Six tests decide choices in four rows". Standard library, exact integers and fractions.

1. Table 1 and the case l = t = 0 (n = 4), and Table 2 (n = 2).
2. The count (4) and formula (6) against direct counting on random systems for n = 4, 2, 0.
3. The core bound on every graph with n = 2, and its least values.
4. The six tests and the sharp example, by direct counting.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import random

PAIRS = list(combinations(range(4), 2))
OPP = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
def f(u): return {1: 1, 2: 2, 3: 2}.get(u, 0)

# ---- 1. finite tables
def table1(l, t):
    v = [(6-l)*(x+y) - 2*x*y - 2*f(x-r) - 2*f(y-t+r)
         for x in range(9) for y in range(9) if abs(x-y) <= l
         for r in range(t+1) if r <= x and t-r <= y]
    return max(v)
T1 = {(l, t): table1(l, t) for l in range(3) for t in range(6) if 3*t <= 16-l}
print('Table 1')
for l in range(3): print(' ', l, [T1.get((l, t), '-') for t in range(6)])
for (l, t), c in T1.items():
    if (l, t) != (0, 0):
        need = Q((6-l)*(16-l) - 3*c, 2)
        assert -(-need // 1) + 2*t >= 32 - 6*l, (l, t)
assert min(u*u+v*v+(8-u-v)**2 + 2*(f(u)+f(v)+f(8-u-v)) for u in range(9) for v in range(9-u)) == 32
for x in range(9):
    for y in range(9):
        if abs(x-y) <= 3: assert 2*(x+y) <= x*y + 6

def g(t, x, y): return min(f(x-r)+f(y-t+r) for r in range(t+1) if r <= x and t-r <= y)
print('Table 2: pairs, m, lower bound for D at t = 0, 1 (n = 2, l = 1)')
pairs = [(x, y) for x in range(5) for y in range(x+1) if x-y <= 1]
rows = []
for a in range(len(pairs)):
    for b in range(a, len(pairs)):
        for c in range(b, len(pairs)):
            tr = [pairs[i] for i in (a, b, c)]
            if sum(map(sum, tr)) != 7: continue
            m = sum(x*y for x, y in tr)
            assert m >= 4
            if m >= 8: continue
            low = []
            for t in (0, 1):
                ok = all(x+y >= t for x, y in tr)
                low.append(m+2*t+max(0, sum(g(t, x, y) for x, y in tr)-2) if ok else None)
            assert all(v is None or v >= 8 for v in low)
            rows.append((tr, m, low)); print(' ', tr, m, low)

# ---- direct counting. A system is (number of labels per row, masses, adjacency set)
def system(n, r, edges):
    lab = [(i, a) for i in range(4) for a in range(n+r)]
    mass = {v: Q(1, 2) if v[1] < n else Q(1, 3) for v in lab}
    adj = {frozenset(e) for e in edges}
    for a in range(n, n+r):
        for i, j in PAIRS: adj.add(frozenset(((i, a), (j, a))))
    return n, r, mass, adj

def direct(S):
    n, r, mass, adj = S
    A = lambda u, v: frozenset((u, v)) in adj
    F = W = T = H = Z = L = E = Q(0)
    for c in product(range(n+r), repeat=4):
        v = [(i, c[i]) for i in range(4)]
        w = mass[v[0]]*mass[v[1]]*mass[v[2]]*mass[v[3]]
        e = {p for p in PAIRS if A(v[p[0]], v[p[1]])}
        if not e: F += w
        if len(e) == 6: L += w
        has = lambda i, j: (min(i, j), max(i, j)) in e
        for p in permutations(range(4)):
            if p[0] < p[3] and has(p[0], p[1]) and has(p[1], p[2]) and has(p[2], p[3]): H += w
            if p[0] == 0 and p[1] < p[3] and has(0, p[1]) and has(p[1], p[2]) and has(p[2], p[3]) and has(p[3], 0): Z += w
    for q in adj:
        u, v = q; E += mass[u]*mass[v]
    nb = {u: [v for v in mass if A(u, v)] for u in mass}
    for u in mass:
        for v, w in combinations(nb[u], 2):
            if v[0] != w[0]:
                W += mass[u]*mass[v]*mass[w]
                if A(v, w): T += mass[u]*mass[v]*mass[w]
    return dict(F=F, E=E, W=W, T=T/3, H=H, Z=Z, L=L)

def stats(n, edges):
    nb = {(i, a): [] for i in range(4) for a in range(n)}
    link = dict.fromkeys(PAIRS, 0)
    for u, v in edges:
        nb[u].append(v); nb[v].append(u); link[min(u[0], v[0]), max(u[0], v[0])] += 1
    s = len(edges); k = sum(len(x) == 2 and x[0][0] != x[1][0] for x in nb.values())
    t = sum(len(x) == 2 and x[1] in nb[x[0]] for x in nb.values())//3
    h = z = 0
    for u, v in edges:
        for a in nb[u]:
            for b in nb[v]:
                if len({a[0], b[0], u[0], v[0]}) == 4:
                    h += 1; z += b in nb[a]
    assert z % 4 == 0
    m = sum(link[p]*link[q] for p, q in OPP)
    return s, m, k, t, h, z//4

def P2(d): return d['F'] - 2 - 2*(4-d['E']) - (d['W']-d['T'])
def formula(n, r, st):
    s, m, k, t, h, z = st
    return 6 - Q(11*r, 9) + Q(r*r, 27) - Q((18-r)*s, 36) + Q(m+2*k-4*t-h, 16)

def verify(n, r, edges):
    st = stats(n, edges); s, m, k, t, h, z = st
    d = direct(system(n, r, edges))
    assert d['E'] == Q(s, 4)+Q(2*r, 3) and d['W'] == Q(k, 8)+Q(4*r, 9) and d['T'] == Q(t, 8)+Q(4*r, 27)
    assert d['H'] == Q(h, 16)+Q(4*r, 27) and d['Z'] == Q(z, 16)+Q(r, 27) and d['L'] == Q(r, 81)
    slack = P2(d)-d['T']-d['Z']+6*d['L']
    assert slack == formula(n, r, st) and slack >= (Q(5, 24) if r == 3 else 0)
    return st, d, slack

rng = random.Random(1)
def sample(n, triangles):
    deg = {(i, a): 0 for i in range(4) for a in range(n)}; E = []
    free = [list(range(n)) for _ in range(4)]
    for _ in range(triangles):
        rows3 = [i for i in range(4) if free[i]]
        if len(rows3) < 3: break
        tri = [(i, free[i].pop()) for i in rng.sample(rows3, 3)]
        for u, v in combinations(tri, 2): E.append((u, v)); deg[u] += 1; deg[v] += 1
    allp = [(u, v) for u, v in combinations(deg, 2) if u[0] != v[0]]; rng.shuffle(allp)
    cap = rng.choice([0, 0, 0, 2, 5])
    for u, v in allp:
        if deg[u] < 2 and deg[v] < 2 and (u, v) not in E and len(E) < 4*n-cap:
            E.append((u, v)); deg[u] += 1; deg[v] += 1
    return E
for _ in range(150): verify(4, 0, sample(4, rng.randrange(5)))
for _ in range(60): verify(2, 3, sample(2, rng.randrange(2)))
print('formula: 210 random systems ok')

# ---- 3. every graph with n = 2
V = [(i, a) for i in range(4) for a in range(2)]
ALL = [(u, v) for u, v in combinations(V, 2) if u[0] != v[0]]
best = {}; count = 0; equal = set()
def walk(i, deg, E):
    global count
    if i == len(ALL):
        count += 1
        s, m, k, t, h, z = stats(2, E); D = m+2*k-4*t-h
        assert 3*D >= 20*s-118
        best[s] = min(best.get(s, 10**9), D)
        if 3*D == 20*s-118: equal.add((s, m, k, t, h, z))
        return
    walk(i+1, deg, E)
    u, v = ALL[i]
    if deg[u] < 2 and deg[v] < 2:
        deg[u] += 1; deg[v] += 1; E.append((u, v))
        walk(i+1, deg, E)
        deg[u] -= 1; deg[v] -= 1; E.pop()
walk(0, dict.fromkeys(V, 0), [])
assert count == 63358
print('all', count, 'graphs with n = 2, least D by s:', dict(sorted(best.items())), 'equality:', equal)
assert equal == {(8, 6, 7, 1, 2, 0), (8, 6, 8, 0, 8, 2)}

# ---- 4. tests
def parse(n, words):
    used = [0]*4; E = []
    for w, cyc in words:
        vs = []
        for ch in w: i = int(ch); vs.append((i, used[i])); used[i] += 1
        E += [(vs[j], vs[j+1]) for j in range(len(vs)-1)]
        if cyc: E.append((vs[-1], vs[0]))
    assert all(x <= n for x in used)
    return E
TESTS = [
    ('0101 0212 0313 2323', (0, 4, 0, 0, 0, 0)),
    ('0303 01320132 1212', (0, 8, 0, 8, 0, 0)),
    ('012 012 0303 123 123', (32, 12, 4, 0, 0, 0)),
    ('0132 0132 0303 1212', (8, 8, 0, 8, 2, 0)),
    ('0202 0303 2323', (0, 0, 0, 0, 0, 4))]
for i, (w, want) in enumerate(TESTS):
    (s, m, k, t, h, z), d, slack = verify(4, 0, parse(4, [(x, True) for x in w.split()]))
    P = 16*P2(d); assert (4*P, k, t, h, z, 16-s) == want and slack == 0
    X = (k-3*t-h, h-4*z, t, z, 16-s); assert [x > 0 for x in X] == [j == i for j in range(5)]
    print('test', i, w, want, 'X =', X, 'F =', d['F'])
st, d, slack = verify(0, 6, []); assert slack == 0 and P2(d) == Q(2, 3)
print('test 5: six cliques, F =', d['F'], 'W T H Z L =', *(str(d[x]) for x in 'WTHZL'), 'P2 =', P2(d))
st, d, slack = verify(2, 3, parse(2, [('012', True), ('03213', True)]))
assert slack == Q(5, 24) and st == (8, 6, 7, 1, 2, 0); print('sharp', st, 'slack', slack, 'F =', d['F'])
st, d, slack = verify(2, 3, parse(2, [('0123', True), ('0132', True)]))
assert slack == Q(5, 24) and st == (8, 6, 8, 0, 8, 2); print('sharp', st, 'slack', slack, 'F =', d['F'])
print('ALL OK')
