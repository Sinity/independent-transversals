"""Exact test of Theorem 2.1 and of the capacity step in its proof: for random nonnegative matrices a with row sums 1 and
column sums at most 1, and random x > 0, Q = e_n(L_1, ..., L_k) satisfies Q(x) >= x_1...x_n, and the coefficient of
x_1...x_n in Q is at least n!/n^n. Usage: python3 theorem_2_1.py   (standard library)"""
import random
from fractions import Fraction as F
from math import factorial, prod
random.seed(21)

def matrix(n, k):
    """A random mixture of injective maps, so every matrix of the kind in the theorem can occur."""
    maps = [random.sample(range(k), n) for _ in range(random.randint(1, 6))]
    w = [random.randint(1, 9) for _ in maps]
    return [[F(sum(t for m, t in zip(maps, w) if m[i] == j), sum(w)) for j in range(k)] for i in range(n)]

def e(n, values):
    c = [F(1)] + [F(0)]*n
    for v in values:
        for d in range(n, 0, -1): c[d] += v*c[d-1]
    return c[n]

def coefficient(a):
    """The sum of the products of a[i][j_i] over all choices of different columns j_i."""
    c = {0: F(1)}
    for row in a:
        d = {}
        for used, v in c.items():
            for j, t in enumerate(row):
                if t and not used >> j & 1: d[used | 1 << j] = d.get(used | 1 << j, 0) + v*t
        c = d
    return sum(c.values())

cases = 0; least = None
while cases < 3000:
    n = random.randint(2, 5); a = matrix(n, random.randint(n, n + 3))
    assert all(sum(r) == 1 for r in a) and all(sum(c) <= 1 for c in zip(*a))
    p = coefficient(a)*n**n/factorial(n); least = p if least is None else min(least, p)
    assert p >= 1
    x = [F(random.randint(1, 30), random.randint(1, 9)) for _ in range(n)]
    assert e(n, [sum(r[j]*t for r, t in zip(a, x)) for j in range(len(a[0]))]) >= prod(x)
    cases += 1
print(f'{cases} matrices, least quotient of the coefficient and n!/n^n: {float(least):.4f}; no violation')
