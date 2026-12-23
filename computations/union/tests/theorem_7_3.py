"""Exact test of Theorem 7.3 on random graphs with claw-free components and random distributions, and of the step Q(x) >= x_1...x_n
in its proof. Usage: python3 theorem_7_3.py   (standard library)"""
import random
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod
random.seed(73)

def component():
    """A random connected claw-free graph on at most five vertices, as a list of neighbour sets."""
    while True:
        s = random.randint(1, 5); nb = [set() for _ in range(s)]; q = random.random()
        for a, b in combinations(range(s), 2):
            if random.random() < q: nb[a].add(b); nb[b].add(a)
        seen = {0}
        while (new := set().union(*(nb[v] for v in seen)) - seen): seen |= new
        claw = any(not (b in nb[a] or c in nb[a] or c in nb[b]) for v in range(s) for a, b, c in combinations(sorted(nb[v]), 3))
        if len(seen) == s and not claw: return nb

def independent(nb, size, start=0, free=None):
    free = set(range(len(nb))) if free is None else free
    if size == 0: yield (); return
    for v in sorted(free):
        if v >= start:
            for t in independent(nb, size - 1, v + 1, free - nb[v] - {v}): yield (v,) + t

def permanent(m):
    return m[0][0] if len(m) == 1 else sum(m[0][j]*permanent([r[:j] + r[j+1:] for r in m[1:]]) for j in range(len(m)) if m[0][j])

cases = tight = tried = kinds = 0; least = None
while cases < 1500:
    tried += 1
    n = random.randint(2, 4); parts = [component() for _ in range(random.randint(1, n + 2))]
    nb = []; nu = []; where = []
    for j, g in enumerate(parts):
        o = len(nb); nb += [{o + b for b in s} for s in g]; where += [j]*len(g)
        w = [random.randint(1, 4) for _ in g]; nu += [F(t, sum(w)) for t in w]
    a = [[random.choice([0, 0, 1, 2, 3]) for _ in parts] for _ in range(n)]
    if any(sum(r) == 0 for r in a): continue
    a = [[F(t, sum(r)) for t in r] for r in a]
    total = [sum(a[i][where[v]] for i in range(n))*nu[v] for v in range(len(nb))]
    load = max(total[v] + sum(total[u] for u in nb[v]) for v in range(len(nb)))
    if load > 1: continue
    sets = list(independent(nb, n)); q = [[a[i][where[v]]*nu[v] for v in range(len(nb))] for i in range(n)]
    p = sum(permanent([[q[i][v] for v in S] for i in range(n)]) for S in sets)*n**n/factorial(n)
    x = [F(random.randint(1, 20), random.randint(1, 5)) for _ in range(n)]
    L = [sum(q[i][v]*x[i] for i in range(n)) for v in range(len(nb))]
    assert p >= 1 and sum(prod(L[v] for v in S) for S in sets) >= prod(x)
    cases += 1; tight += load == 1; kinds += any(len(g) - 1 > len(s) for g in parts for s in g)
    least = p if least is None else min(least, p)
print(f'{cases} cases ({tight} with a closed neighbourhood of weight 1, {kinds} with a component that is not complete), '
      f'least quotient {float(least):.4f}; no violation')
