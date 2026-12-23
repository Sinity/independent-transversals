"""Complete exact check of the certificate for (C_4), n >= 28. Usage: python3 check_quadruples.py quadruples_28.json

Claim: E phi - n(n-1)(n-2)(n-3)/16 = sum of coeff(n-28) * term, for all n and all systems of rows, where
phi = v(v-1)(v-2)(v-3) - 2n (v-n/2)^2 sum_i C(h_i,2), v = n-2h, and all coefficients are >= 0.
Both sides are written as combinations of patterns: some labels, a rule which of them share a row, and some
conflicts between them. The value of a pattern is the sum, over all ways to assign different rows of the system,
of the probability of these conflicts. The coefficients of each pattern are polynomials in n; they must agree.
The program also checks that every term has five factors and that every coeff has degree at most two.
"""
import json, sys
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import lcm

if not __debug__: sys.exit('Do not use python3 -O: it would skip the checks.')

def add(p, q):
    if len(p) < len(q): p, q = q, p
    return tuple(a + (q[i] if i < len(q) else 0) for i, a in enumerate(p))
def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i+j] += a * b
    return tuple(r)

@lru_cache(None)
def canon(rows, edges):
    """Normal form of a pattern: rows[x] is the row of the label x, edges are pairs of labels."""
    m = len(rows); nb = [[] for _ in rows]; mates = [[y for y in range(m) if y != x and rows[y] == rows[x]] for x in range(m)]
    for x, y in edges: nb[x].append(y); nb[y].append(x)
    def refine(col):
        while True:
            key = [(col[x], tuple(sorted(col[y] for y in nb[x])), tuple(sorted(col[y] for y in mates[x]))) for x in range(m)]
            rank = {k: i for i, k in enumerate(sorted(set(key)))}; new = [rank[k] for k in key]
            if len(rank) == len(set(col)): return new
            col = new
    def best(col):
        col = refine(col)
        if len(set(col)) == m:
            r = [0] * m
            for x in range(m): r[col[x]] = min(col[y] for y in [x] + mates[x])
            return tuple(r), tuple(sorted(tuple(sorted((col[x], col[y]))) for x, y in edges))
        c = min(k for k in col if col.count(k) > 1)
        return min(best([2*k + (k == c and x != z) for x, k in enumerate(col)]) for z in range(m) if col[z] == c)
    return best([0] * m) if m else ((), ())

def reduce(rows, edges, R):
    """Leave out labels without conflicts. Each row that becomes empty gives a factor n - (number of other rows)."""
    used = sorted({x for e in edges for x in e}); name = {x: i for i, x in enumerate(used)}; rn = {}
    r = tuple(rn.setdefault(rows[x], len(rn)) for x in used); poly = (1,)
    for k in range(len(rn), R): poly = mul(poly, (-k, 1))
    return canon(r, tuple(sorted(tuple(sorted((name[x], name[y]))) for x, y in edges))), poly

def expand(term):
    """The term as a combination of patterns, as {pattern: polynomial in n}. Factors: c, d = 1-c, s = 1/2 - load."""
    states = [(tuple(term['rows']), frozenset(), max(term['rows']) + 1, F(1))]
    for f in term['factors']:
        new = []
        for rows, E, R, q in states:
            if f[0] == 's':
                new.append((rows, E, R, q/2)); x = f[1]; y = len(rows)
                for j in range(R + 1):
                    if j != rows[x]: new.append((rows + (j,), E | {(x, y)}, max(R, j+1), -q))
            else:
                x, y = sorted(f[1:]); assert rows[x] != rows[y]; e = E | {(x, y)}
                if f[0] == 'd': new += [(rows, E, R, q), (rows, e, R, -q)]
                else: assert f[0] == 'c'; new.append((rows, e, R, q))
        states = new
    out = defaultdict(lambda: (0,))
    for rows, E, R, q in states:
        k, p = reduce(rows, tuple(sorted(E)), R); out[k] = add(out[k], tuple(q*a for a in p))
    return out

def phi(edges):
    """phi for a graph of conflicts, as a polynomial in n."""
    v = (-2*len(edges), 1); deg = defaultdict(int)
    for x, y in edges: deg[x] += 1; deg[y] += 1
    p = (1,)
    for i in range(4): p = mul(p, add(v, (-i,)))
    w = add(v, (0, F(-1, 2))); P = sum(d*(d-1)//2 for d in deg.values())
    return add(p, mul((0, -2*P), mul(w, w)))

def left():
    """E phi: phi(H) is the sum of mu(G) over the subgraphs G of H, and mu(G) = 0 for more than 4 edges."""
    out = defaultdict(lambda: (0,))
    level = {()}
    for size in range(6):
        for G in level:
            mu = (0,)
            for k in range(size + 1):
                for S in combinations(G, k): mu = add(mu, tuple((-1)**(size-k)*a for a in phi(S)))
            if size == 5: assert not any(mu); continue
            r = len({x for e in G for x in e}); E = {tuple(sorted(e)) for e in G}
            aut = sum(all(tuple(sorted((g[x], g[y]))) in E for x, y in E) for g in permutations(range(r)))
            key = canon(tuple(range(r)), G); out[key] = add(out[key], tuple(F(a, aut) for a in mu))
        nxt = {}
        for G in level:                                     # one graph of each kind, with vertices 0..r-1
            r = len({x for e in G for x in e})
            for e in combinations(range(r + 2), 2):
                if e in G or (e[1] == r + 1 and e[0] != r): continue
                H = tuple(sorted(G + (e,))); nxt.setdefault(canon(tuple(range(len({x for f in H for x in f}))), H), H)
        level = set(nxt.values())
    return out

def main():
    D = json.load(open(sys.argv[1])); n0 = D['n0']; assert n0 == 28
    terms = [(t, [F(c) for c in t['coeff']]) for t in D['terms']]
    assert all(c >= 0 for _, co in terms for c in co)
    assert all(len(t['factors']) == 5 and len(co) <= 3 for t, co in terms)
    den = lcm(*(c.denominator for _, co in terms for c in co)); total = defaultdict(lambda: (0,))
    for t, co in terms:
        poly = (0,); power = (1,)
        for c in co: poly = add(poly, tuple(int(c*den)*a for a in power)); power = mul(power, (-n0, 1))
        for k, p in expand(t).items(): total[k] = add(total[k], mul(p, poly))
    lhs = left(); base = (1,)
    for i in range(4): base = mul(base, (-i, 1))
    lhs[((), ())] = add(lhs[((), ())], tuple(F(-a, 16) for a in base))
    for k in set(total) | set(lhs):
        assert not any(add(total[k], tuple(-den*a for a in lhs[k]))), ('patterns differ', k)
    print(len(terms), 'terms, all coefficients >= 0;', len(total), 'patterns agree as polynomials in n')

main()
