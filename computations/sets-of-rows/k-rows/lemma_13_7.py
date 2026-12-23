"""Clear rows, Lemma 13.7: the size of eta in  w = q [1 + alpha e - h M + eta],  measured in units of epsilon^2 = (k/n)^2.
Unions of N copies of a small system (rows of mass 2, loads at most 1) with n = s*k rows, s >= 1000. The numbers T_k of a
union are the coefficients of a power of a polynomial, so no choices in the large system are listed. 60 digits.
k is 3, 4 and a random number from kmax/5 to kmax.
usage: python3 lemma_13_7.py [systems] [seed] [kmax]"""
import random, sys
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F
getcontext().prec = 60
def dec(x): return Dec(x.numerator)/Dec(x.denominator)
def choices(rows, m, nb, dead=frozenset()):
    """coefficients: mass of the choices of j labels in j different rows, no two in conflict, none in dead"""
    out = [F(0)]*(len(rows)+1)
    def go(i, j, mass, bad):
        if i == len(rows): out[j] += mass; return
        go(i+1, j, mass, bad)
        for x in rows[i]:
            if x not in bad: go(i+1, j+1, mass*m[x], bad | nb[x])
    go(0, 0, F(1), frozenset(dead)); return out
def power(p, N, K):
    """first K+1 coefficients of p^N, with p[0] = 1"""
    r = [Dec(1)]
    for j in range(1, K+1):
        r.append(sum((Dec(N*i-(j-i))*p[i]*r[j-i] for i in range(1, min(j, len(p)-1)+1)), Dec(0))/j)
    return r
def system(rnd):
    n0 = rnd.randint(2, 5); d = rnd.choice([1, 2, 3]); L = [(i, a) for i in range(n0) for a in range(2*d)]
    nb = {x: set() for x in L}; pairs = [(x, y) for x in L for y in L if x[0] < y[0]]; rnd.shuffle(pairs)
    kind = rnd.random()
    if kind < .3 and n0 > 2:                                  # a ring, damaged afterwards
        for i in range(n0):
            for a in range(d):
                for b in range(d, 2*d): nb[(i, a)].add(((i+1) % n0, b)); nb[((i+1) % n0, b)].add((i, a))
        for _ in range(rnd.randint(0, 4)):
            x = rnd.choice(L)
            if nb[x]: y = rnd.choice(sorted(nb[x])); nb[x].discard(y); nb[y].discard(x)
    if kind > .3 and kind < .6: pairs.sort(key=lambda p: p[0][1] != p[1][1])
    for x, y in pairs[:rnd.randint(0, len(pairs))]:
        if y not in nb[x] and len(nb[x]) < d and len(nb[y]) < d: nb[x].add(y); nb[y].add(x)
    return n0, d, L, nb
def main(count, seed, kmax):
    rnd = random.Random(seed); low = high = (Dec(0), None); tests = 0
    for _ in range(count):
        n0, d, L, nb = system(rnd); m = {x: F(1, d) for x in L}; rows = [[x for x in L if x[0] == i] for i in range(n0)]
        e0 = F(sum(m[x]*m[y] for x in L for y in nb[x]))/2; P = [dec(c) for c in choices(rows, m, nb)]
        for k in (3, 4, rnd.randint(max(5, kmax//5), kmax)):
            N = -(-rnd.choice([1000, 1000, 2000, 10000])*k//n0); n = N*n0; eps = F(k, n); e = N*e0
            T = power(P, N, k)[k]; rest = power(P, N-1, k-2)
            h = F(k-2, 2*n); q = F(k*(k-1), 4*(n-k+1)*(n-k+2))*(1-4*h); al = F(2*k-3, 2*n*n)
            pairs = [(x, y) for x in L for y in L if x[0] < y[0]]
            for x, y in rnd.sample(pairs, min(4, len(pairs))):
                others = [r for i, r in enumerate(rows) if i not in (x[0], y[0])]; dead = nb[x] | nb[y]
                M = F(sum(m[v] for v in dead if v[0] not in (x[0], y[0])))
                s = [dec(c) for c in choices(others, m, nb, dead)]
                w = sum((s[j]*rest[k-2-j] for j in range(min(len(s), k-1))), Dec(0))/T
                eta = (w/dec(q) - dec(1+al*e-h*M))/dec(eps*eps); tests += 1
                assert abs(eta) <= 13
                if eta < low[0]: low = (eta, (n0, d, k, n))
                if eta > high[0]: high = (eta, (n0, d, k, n))
    print(tests, "values; eta/epsilon^2 between", round(float(low[0]), 4), low[1], "and", round(float(high[0]), 4), high[1], " (rows, d, k, n)")
main(int(sys.argv[1]) if len(sys.argv) > 1 else 300, int(sys.argv[2]) if len(sys.argv) > 2 else 1, int(sys.argv[3]) if len(sys.argv) > 3 else 40)
