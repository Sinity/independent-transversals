#!/usr/bin/env python3
"""Checks for the section "Choices on k of the n rows". Standard library only; about one minute.
Exact fractions, except the printed error quotients and the test of (13.18), which uses floats with a tolerance.
A test that fails stops the program. Systems are random; a pass is evidence, not a proof, except for the two point inequalities."""
import itertools as it, random, time
from fractions import Fraction as F
from functools import reduce
from math import comb
rng = random.Random(77)
ring = lambda n: [2] if n == 0 else [2*n*comb(2*n-k, k)//(2*n-k) for k in range(n+1)]      # r_{n,k}
path = lambda n: [comb(2*n-k+1, k) for k in range(n+1)]
prod = lambda l: reduce(lambda a, b: a*b, l, F(1))
mul = lambda a, b: [sum(a[i]*b[k-i] for i in range(len(a)) if 0 <= k-i < len(b)) for k in range(len(a)+len(b)-1)]

def point_inequality(m):
    """least value of 1[no edge] - right side over all graphs on m = 4 or 5 vertices"""
    P = list(it.combinations(range(m), 2)); least = 9
    for mask in range(1 << len(P)):
        E = [P[i] for i in range(len(P)) if mask >> i & 1]; h = len(E); M = W = J = L = 0
        S = sum(comb(sum(v in e for e in E), 3) for v in range(m))
        for e, f in it.combinations(E, 2):
            if set(e) & set(f):
                W += 1; rest = set(range(m))-set(e)-set(f); J += sum(set(g) <= rest for g in E)
            else: M += 1
        for a, b in E:
            L += sum(tuple(sorted((a, k))) in E and tuple(sorted((b, l))) in E for k, l in it.permutations(set(range(m))-{a, b}, 2))
        rhs = 1-h+M+F(W, 2)-F(L, 2) if m == 4 else 1-h+M+F(2, 3)*(W-J)-F(L, 2)-F(S, 3)
        least = min(least, (h == 0)-rhs)
    return least

def random_graph(n, d, near):
    """rows of 2d labels, at most d conflicts; near > 0: start from a ring in which each conflict stays with that probability"""
    adj = {(i, a): set() for i in range(n) for a in range(2*d)}
    pairs = [(x, y) for x in adj for y in adj if x[0] < y[0]]; rng.shuffle(pairs)
    if rng.random() < .3: pairs = pairs[:rng.randint(0, len(pairs))]
    if near: pairs = [((i, a), ((i+1) % n, b)) for i in range(n) for a in range(d) for b in range(d, 2*d) if rng.random() < near]+pairs
    for x, y in pairs:
        if y not in adj[x] and len(adj[x]) < d and len(adj[y]) < d: adj[x].add(y); adj[y].add(x)
    return adj

def no_overlap_graph(n, d):
    """two neighbours of a label in different rows are always adjacent: complete multipartite pieces and pieces on two rows"""
    free = {i: [(i, a) for a in range(2*d)] for i in range(n)}; adj = {x: set() for i in free for x in free[i]}
    for _ in range(12):
        rows = rng.sample(range(n), min(rng.choice([2, 2, 3, 4]), n)); size = {r: rng.randint(1, d) for r in rows}
        if len(rows) > 2 and any(sum(size.values())-size[r] > d for r in rows) or any(len(free[r]) < size[r] for r in rows): continue
        part = {r: [free[r].pop(rng.randrange(len(free[r]))) for _ in range(size[r])] for r in rows}
        for r, s in it.combinations(rows, 2):
            for x, y in it.product(part[r], part[s]):
                if len(rows) > 2 or rng.random() < .9 and len(adj[x]) < d and len(adj[y]) < d: adj[x].add(y); adj[y].add(x)
    return adj

def counts(adj, rows, avoid=frozenset()):
    """numbers of choices without conflict in exactly k of the given rows"""
    rows = list(rows); lab = [[x for x in adj if x[0] == i and x not in avoid] for i in rows]; out = [0]*(len(rows)+1)
    def go(i, blocked, k):
        if i == len(rows): out[k] += 1; return
        go(i+1, blocked, k)
        for x in lab[i]:
            if x not in blocked: go(i+1, blocked | adj[x], k+1)
    go(0, frozenset(), 0); return out

def total(adj, d, rows, z):
    """Z(rows) with an extra label of mass z[i] in row i"""
    def go(k, blocked):
        if k == len(rows): return F(1)
        i = rows[k]
        return z[i]*go(k+1, blocked)+sum(F(1, d)*go(k+1, blocked | adj[i, a]) for a in range(2*d) if (i, a) not in blocked)
    return go(0, frozenset())

R = lambda n, z: sum(c*z**(n-k) for k, c in enumerate(ring(n)))
def x_l(l, z):
    x = F(0)
    for _ in range(l): x = 1/(2+z-x)
    return x

print('13.1 point inequalities on 4 and 5 vertices, least slack:', point_inequality(4), point_inequality(5))
for n in range(4, 200):
    f = lambda q: comb(n, 4)-comb(n-2, 2)*q-q/8+q*q/2-F(n-4, 4)*q+(F(n-5)*q*q/n if n >= 5 else -q/4)
    g = lambda q: comb(n, 5)-comb(n-2, 3)*q+(n-4)*(-q/8+q*q/2-F(n-5, 8)*q+(F(n-7)*q*q/(2*n) if n >= 7 else F(n-7, 8)*q))
    for k, p in ((4, f), (5, g)):
        if n >= k: assert p(F(n, 4)) == F(ring(n)[k], 2**k) and p(F(n, 4)-F(1, 1000)) > p(F(n, 4))
print('13.1 end values equal r_{n,k}/2^k and slopes negative for n < 200')
for a in range(1, 12):
    for b in range(1, a+1):
        assert mul(ring(a), ring(b)) == [x+(ring(a-b)[k-2*b] if k >= 2*b else 0) for k, x in enumerate(ring(a+b))]
assert mul(ring(3), ring(3))[:6] == ring(6)[:6]
print('unions: the product rule for a, b < 12; two rings of three rows agree with the ring of six up to k = 5')

t0 = time.time(); c = 0; least = {}
while time.time()-t0 < 12:
    n = rng.choice([2, 3, 4, 5, 6]); d = rng.choice([1, 2, 3] if n <= 4 else [1, 2]); t = counts(random_graph(n, d, rng.choice([0, .6, .9, .97])), range(n)); c += 1
    T = [F(t[k], d**k) for k in range(n+1)]
    for k in range(n+1):
        assert T[k] >= ring(n)[k]; least[k] = min(least.get(k, 9), T[k]/ring(n)[k])
        if k < n: assert (k+1)*T[k+1] >= (2*n-3*k)*T[k]
print('T_k >= r_{n,k} and the greedy line on', c, 'graphs; least T_k/r_{n,k}:', {k: str(v) for k, v in least.items()})

t0 = time.time(); seen = {'all z = 3': 0, 'unequal z >= 3': 0}
while time.time()-t0 < 14:
    n = rng.choice([2, 3, 4, 5]); d = rng.choice([1, 2, 3] if n < 5 else [1, 2]); adj = random_graph(n, d, rng.choice([0, .7, .95, 1])); kind = rng.choice(list(seen))
    z = [F(3)]*n if kind == 'all z = 3' else [3+rng.choice([F(0), F(0), F(1), F(5), F(1, 2), F(40)]) for _ in range(n)]
    Z = total(adj, d, list(range(n)), z); assert Z**n >= prod(R(n, x) for x in z)
    b = sum(2+z[i]-Z/total(adj, d, [j for j in range(n) if j != i], z) for i in range(n)); assert b <= 2*sum(x_l(n-1, x) for x in z); seen[kind] += 1
print('13.2 and (13.9), graphs:', seen)

t0 = time.time(); c = 0
while time.time()-t0 < 10:
    n = rng.choice([2, 3, 4, 5]); d = rng.choice([2, 3] if n < 5 else [2]); adj = no_overlap_graph(n, d); z = [rng.choice([F(0), F(0), F(1, 3), F(1), F(4)])]*n
    Z = total(adj, d, list(range(n)), z); assert Z >= R(n, z[0]); c += 1
    for i in range(n):
        M = total(adj, d, [j for j in range(n) if j != i], z); assert M == 0 or Z/M-z[0] >= 2-2*x_l(n-1, z[0])
print('13.3, with h_i >= 2-2x_{n-1} for every row,', c, 'systems with z = 0, 1/3, 1 or 4')

for _ in range(400):                                                                        # (13.18)
    n = rng.randint(2, 8); a = {}
    for i in range(n):
        left = 1.99; js = [j for j in range(n) if j != i]; rng.shuffle(js)
        if rng.random() < .7: js = list(dict.fromkeys([(i+1) % n]+[(i-1) % n]*(n > 2)+js))
        for j in js: a[i, j] = v = min(left, rng.choice([1, 1, .95, .7, rng.random()*2])); left -= v
    e = {(i, j): min(a[i, j], a[j, i], a[i, j]*a[j, i]) for i, j in it.combinations(range(n), 2)}
    strong = {p for p in e if min(a[p], a[p[::-1]]) > 2/3}; deg = [sum(i in p for p in strong) for i in range(n)]; assert max(deg) <= 2
    star = {p: 0 if p not in strong else 2 if deg[p[0]] == deg[p[1]] == 1 else 1 for p in e}
    assert sum(max(0, e[p]-star[p]) for p in e) <= 3*sum(a[j, i]*max(0, 1-a[i, j]) for i, j in a)+1e-9
print('(13.18) from (13.17) on 400 random families of sets')

def power(a, m, K):
    cut = lambda a, b: [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(K+1)]; a = ([F(x) for x in a]+[F(0)]*(K+1))[:K+1]; r = [F(1)]+[F(0)]*K
    while m:
        if m & 1: r = cut(r, a)
        a = cut(a, a); m >>= 1
    return r
lo = hi = 0
for _ in range(60):                                                                         # Lemma 13.7 on unions of m copies
    n0 = rng.choice([3, 4]); d = rng.choice([1, 2]); adj = random_graph(n0, d, rng.choice([0, .5, .9])); k = rng.choice([3, 4, 6, 9]); m = k*rng.choice([400, 1000])//n0; n = n0*m
    conf = [(x, y) for x in adj for y in adj[x]]
    if not conf or 1000*k > n: continue
    x, y = rng.choice(conf); norm = lambda t: [F(v, d**i) for i, v in enumerate(t)]+[F(0)]*k; one = norm(counts(adj, range(n0))); rest = power(one[:n0+1], m-1, k)
    U = frozenset(v for v in adj[x] | adj[y] if v[0] not in (x[0], y[0])); M = F(len(U), d); sub = norm(counts(adj, [r for r in range(n0) if r not in (x[0], y[0])], U))
    w = sum(rest[i]*sub[k-2-i] for i in range(k-1))/sum(rest[i]*one[k-i] for i in range(k+1)); e = m*F(len(conf), 2*d*d); h = F(k-2, 2*n)
    q = F(k*(k-1), 4*(n-k+1)*(n-k+2))*(1-4*h); eta = (w/q-1-F(2*k-3, 2*n*n)*e+h*M)/F(k, n)**2; assert abs(eta) <= 13; lo = min(lo, eta); hi = max(hi, eta)
print('13.7: eta/eps^2 between', round(float(lo), 3), 'and', round(float(hi), 3))

for n in range(3, 9):                                                                       # Theorem 13.8, ring with d = 1
    adj = {(i, s): {((i+1) % n, 1)} if s == 0 else {((i-1) % n, 0)} for i in range(n) for s in (0, 1)}; p0 = path(n-2)
    for x, y in it.product([(0, 0), (0, 1)], [(j, s) for j in range(1, n) for s in (0, 1)]):
        p = counts(adj, [r for r in range(n) if r not in (0, y[0])], frozenset(adj[x] | adj[y]))
        assert p == p0 if y in adj[x] else all(p[k] <= p0[k]-1 for k in range(1, n-1))
print('13.8: pi <= pi_0 - 1 unless x, y are in conflict, for n = 3 to 8')
