# Copyright 2026 Sinity
# SPDX-License-Identifier: Apache-2.0
"""Section 9 of "Independent transversals with few agreements": for a graph with five rows and
d = 12 the uniform law fails (31), and the exact least energy satisfies it. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import prod

# In each row, label group 1 conflicts with group 0 of the next row.
# Group 2 has no conflicts. Group sizes are in actual vertices.
groups = [(11, 11, 2)] + [(12, 12)] * 4
d, theta = 12, 4
assert all(sum(g) == 2*d and max(g[:2]) <= d for g in groups)
words = [x for x in product(*(range(len(g)) for g in groups))
         if not any(x[i-1] == 1 and x[i] == 0 for i in range(len(x)))]
assert len(words) == 7

def kernel(x, y):
    return prod(1 + F(theta-1, g[u]) for g, u, v in zip(groups, x, y) if u == v)

def normalize(m):
    return [F(w, sum(m)) for w in m]

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

K = [[kernel(x, y) for y in words] for x in words]
flat = normalize([prod(g[u] for g, u in zip(groups, x)) for x in words])
flat_value = dot(flat, [dot(k, flat) for k in K])
ring = (1 + (1 + F(theta-1, d))**len(groups))/2

# Solve K v = 1 over the rationals. A constant potential and feasibility
# suffice for optimality, independently of how the candidate was found.
a = [row + [F(1)] for row in K]
for i in range(len(a)):
    a[i] = [F(z, a[i][i]) for z in a[i]]
    for j in range(len(a)):
        if j != i:
            a[j] = [x - a[j][i]*y for x, y in zip(a[j], a[i])]
p = normalize([row[-1] for row in a])
assert min(p) > 0 and sum(p) == 1
value = dot(K[0], p)
assert all(dot(row, p) == value for row in K)
assert value < ring < flat_value
assert F(98657826777, 10**11) < value/ring < F(98657826778, 10**11)
assert F(104036740, 10**8) < flat_value/ring < F(104036741, 10**8)
print("Ring", ring, "Uniform", flat_value, "Minimum", value)
print("Ratios", flat_value/ring, value/ring)
for x, w in zip(words, p):
    print("".join(map(str, x)), w)
