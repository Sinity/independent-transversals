"""Random tests of the statements that are new in the merged paper. Evidence only, floating point.
Theorem 1.1 for positive empty weights, the sum (25) for costs in [0,1], and 2C <= S <= 3C in Section 15.2.
Standard library only.   python3 -I new_statements.py [seed seconds]"""
import random, sys, time
from itertools import product, combinations
from math import sqrt
seed, limit = (sys.argv[1:] + ['1', '20'][len(sys.argv) - 1:])[:2]
rng = random.Random(int(seed)); end = time.time() + float(limit)


def ring(n, h):
    """n rows of 2h labels, labels 0..h-1 face the row before, h..2h-1 the next one"""
    c = {}
    for i in range(n):
        for a in range(h, 2 * h):
            for b in range(h):
                c[(i, a), ((i + 1) % n, b)] = c[((i + 1) % n, b), (i, a)] = 1.0
    return c


def system(n, h, hard):
    """random costs, scaled so that all loads are at most one; sometimes a damaged ring"""
    labels = [(i, a) for i in range(n) for a in range(2 * h)]
    if rng.random() < .5:
        c = ring(n, h)
        for e in list(c):
            if rng.random() < .15:
                c[e] = c[e[::-1]] = 0.0 if hard else rng.random()
    else:
        c = {}
    pairs = [(x, y) for x, y in combinations(labels, 2) if x[0] != y[0]]
    rng.shuffle(pairs)
    load = {x: sum(c.get((x, y), 0) for y in labels) / h for x in labels}
    for x, y in pairs:
        room = h * (1 - max(load[x], load[y])); old = c.get((x, y), 0)
        if hard:
            if old == 0 and room >= 1 - 1e-9 and rng.random() < .7: c[x, y] = c[y, x] = 1.0; load[x] += 1 / h; load[y] += 1 / h
        elif room > 0:
            add = min(1 - old, room * rng.choice((1, rng.random())))
            c[x, y] = c[y, x] = old + add; load[x] += add / h; load[y] += add / h
    return labels, c, load


def total(n, h, c, u, z):
    s = 0.0
    for w in product(range(-1, 2 * h), repeat=n):
        p = 1.0; t = []
        for i, a in enumerate(w):
            if a < 0: p *= z
            else:
                p /= h
                for y in t: p *= 1 - u * c.get(((i, a), y), 0)
                t.append((i, a))
        s += p
    return s


worst = 9; tests = sums = trees = 0
while time.time() < end:
    n = rng.choice((3, 3, 4)); h = rng.choice((1, 1, 2)) if n == 4 else rng.choice((1, 2))
    hard = rng.random() < .3
    labels, c, load = system(n, h, hard)
    assert max(load.values()) <= 1 + 1e-9
    u = rng.random(); z0 = max(0, .9 * (u - .72)); z = z0 + rng.choice((0, rng.random() * .5))
    if rng.random() < .2: u, z = 1.0, 1 / (rng.uniform(1e-9, 6300/1369))
    l = (z + 2 + sqrt((z + 2) ** 2 - 4 * u)) / 2
    q = total(n, h, c, u, z) / (l ** n + (u / l) ** n)
    assert q >= 1 - 1e-9, (n, h, c, u, z, q); tests += 1
    part = lambda y, i: sum(c.get((y, (i, a)), 0) for a in range(2 * h)) / h
    D = sum(1 - load[y] for y in labels) / h
    S = sum(sum(part(y, i) * part(y, j) for i in range(n) for j in range(n) if i != j) for y in labels) / h
    if D + S > .05: worst = min(worst, q)
    m = rng.random(); e = {x: m * rng.random() for x in labels}
    left = sum(part(y, i) * (1 - c.get((y, (i, a)), 0)) * e[i, a] for y in labels for i in range(n) if i != y[0] for a in range(2 * h)) / h ** 2
    E = sum(e.values()) / h
    assert left <= min(2 * E, E + m * (2 * D + S)) + 1e-9; sums += 1
    if hard:
        P = T = 0
        for r3 in combinations(range(n), 3):
            for w in product(range(2 * h), repeat=3):
                x = [(i, a) for i, a in zip(r3, w)]
                k = sum(c.get((x[i], x[j]), 0) > 0 for i, j in ((0, 1), (0, 2), (1, 2)))
                P += (k == 2) + 3 * (k == 3); T += k == 3
        P /= h ** 3; T /= h ** 3; C = P - T
        assert abs(S - 2 * P) < 1e-9 and 2 * C <= S + 1e-9 and S <= 3 * C + 1e-9; trees += 1
print(f'ring bound {tests} systems, sum (25) {sums}, trees {trees}: no violation; least ratio with D+S > 0.05: {worst:.6f}')
