"""Tests of Section 8 with exact fractions: Theorem 8.1 and its case of equality for random doubly stochastic
matrices, and Theorem 8.2 for random weighted systems with the union condition. Usage: python3 section_8.py"""
import random
from fractions import Fraction as Q
from itertools import product
from math import comb, perm, prod

rng = random.Random(3)

for _ in range(60):
    n = rng.choice([3, 4, 5])
    A = [[Q(0)] * n for _ in range(n)]
    weights = [rng.randint(1, 5) for _ in range(6)]
    for z in weights:
        p = rng.sample(range(n), n)
        for i in range(n):
            A[i][p[i]] += Q(z, sum(weights))
    mean = [Q(0)] * (n + 1)
    for x in product(range(n), repeat=n):
        w = prod(A[i][x[i]] for i in range(n))
        u = sum(x.count(v) == 1 for v in x)
        for k in range(n + 1):
            mean[k] += w * comb(u, k)
    flat = all(a == Q(1, n) for row in A for a in row)
    for k in range(1, n + 1):
        bound = comb(n, k) * Q(perm(n, k) * (n - k) ** (n - k), n ** n)
        assert mean[k] >= bound and (mean[k] == bound) == flat
print("Theorem 8.1: 60 matrices")

count = 0
while count < 300:
    n = rng.choice([2, 3, 4, 5])
    labels = rng.choice([n, n + 1])
    w = {}
    for i in range(n):
        v = [rng.randint(1, 6) if rng.random() < .7 else 3 for _ in range(labels)]
        for a in range(labels):
            w[i, a] = Q(v[a], sum(v))
    N = {x: {y for y in w if y[0] != x[0] and y[1] == x[1]} for x in w}
    for _ in range(rng.randint(0, 5)):
        x, y = rng.sample(sorted(w), 2)
        if x[0] != y[0]:
            N[x] ^= {y}
            N[y] ^= {x}
    if any(sum(w[z] for z in N[x] | N[y]) > 1 for x in w for y in N[x]):
        continue
    count += 1
    mean = sum(w[x] * prod(1 - sum(w[y] for y in N[x] if y[0] == i) for i in range(n)) for x in w)
    assert mean >= n * Q(n - 1, n) ** (n - 1)
print("Theorem 8.2:", count, "systems")
print("no violation")
