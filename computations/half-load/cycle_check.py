#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Random tests of Section 7 of "Independent choices with load one half" (not a proof).

    python3 -I cycle_check.py [SEED] [NUMBER]

Every test draws variables on a cycle of length 3 to 6 with loads at most 1/2, computes the probability of no conflict
exactly by transfer matrices, and compares it with (4), (5), (6), (7) and, under condition B, with (8) and the last lines of 7.4.
"""
import itertools, random, sys

def system(rng, kind):
    n = rng.randint(3, 6)
    size = [rng.randint(2, 6) for _ in range(n)]
    p = []
    for k in size:
        w = [rng.choice([1, 1, 1, 2, 3, .2]) for _ in range(k)]; p.append([x / sum(w) for x in w])
    side = None
    if kind == 'B':   # exceptional indices pairwise not adjacent; other values look to one side only
        exc = set()
        for i in rng.sample(range(n), n):
            if (i - 1) % n not in exc and (i + 1) % n not in exc and rng.random() < .8: exc.add(i)
        side = [[rng.randint(0, 1) for _ in p[i]] if i not in exc else None for i in range(n)]
    pairs = [(i, a, b) for i in range(n) for a in range(size[i]) for b in range(size[(i + 1) % n])]
    rng.shuffle(pairs)
    left = [[0.] * k for k in size]; right = [[0.] * k for k in size]
    con = [set() for _ in range(n)]; density = rng.choice([.3, .7, 1])
    for i, a, b in pairs:
        j = (i + 1) % n
        if rng.random() > density: continue
        if side and (side[i] and side[i][a] != 1 or side[j] and side[j][b] != 0): continue
        if left[i][a] + right[i][a] + p[j][b] <= .5 + 1e-12 and left[j][b] + right[j][b] + p[i][a] <= .5 + 1e-12:
            con[i].add((a, b)); right[i][a] += p[j][b]; left[j][b] += p[i][a]
    return n, p, con, left, right

def free(n, p, con):
    total = 0.
    for s in range(len(p[0])):
        v = {s: p[0][s]}
        for i in range(n - 1):
            v = {b: p[i + 1][b] * sum(x for a, x in v.items() if (a, b) not in con[i]) for b in range(len(p[i + 1]))}
        total += sum(x for a, x in v.items() if (a, s) not in con[n - 1])
    return total

def periodic(n, e, start):
    y = start
    for _ in range(4000):
        old = y
        for i in range(n): y = 2 - e[i] / y
        if abs(y - old) < 1e-15: break
    a = [y]
    for i in range(n - 1): a.append(2 - e[i] / a[-1])
    return a

def mu(verts, n, a, e):
    """matching sum of the subgraph of the cycle on verts"""
    vs = sorted(verts); edges = [i for i in vs if (i + 1) % n in verts]; tot = 0.
    for r in range(len(vs) // 2 + 1):
        for J in itertools.combinations(edges, r):
            if len({x for i in J for x in (i, (i + 1) % n)}) == 2 * r:
                t = 2. ** (len(vs) - 2 * r)
                for i in J: t *= -e[i]
                tot += t
    return tot

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    number = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    rng = random.Random(seed); count = {'A': 0, 'B': 0, 'neither': 0}; least = 9.; eps = 1e-6
    for t in range(number):
        n, p, con, l, r = system(rng, rng.choice('AB'))
        P = free(n, p, con)
        h = [sum(p[i][a] * r[i][a] for a in range(len(p[i]))) for i in range(n)]
        beta = [1 - sum(q * (1 - x) * (1 - y) for q, x, y in zip(p[i], l[i], r[i])) for i in range(n)]
        w = [8 * sum(q * x * y for q, x, y in zip(p[i], l[i], r[i])) for i in range(n)]
        e = [4 * x for x in h]
        assert max(beta) <= .5 + eps
        exc = [w[i] > 1e-14 for i in range(n)]
        A = max(h) <= 12 / 49; B = not any(exc[i] and exc[(i + 1) % n] for i in range(n))
        a = periodic(n, e, 2.)   # the largest fixed point, in [8/7, 2] under A
        prod = 1.
        for i in range(n):
            assert 1 - eps <= a[i] <= 2 + eps and (not A or a[i] >= 8 / 7 - eps)
            assert abs(e[i] - a[i] * (2 - a[(i + 1) % n])) < 1e-4, (e, a)
            prod *= a[i]
        for i in range(n):
            pp, x, q = a[i - 1] - 1, a[i] - 1, a[(i + 1) % n] - 1
            assert abs(2 * (1 - beta[i]) - (2 - (e[i - 1] + e[i]) / 2 + w[i] / 4)) < 1e-9                 # (5)
            assert abs(2 * (1 - beta[i]) - (a[(i + 1) % n] - (1 - x) * (pp + q) / 2 + w[i] / 4)) < 1e-4   # (6)
            if A: assert w[i] <= 2 * (1 - x) * (pp + q) + eps
        assert 2 ** n * P >= prod - 1e-4                                                                  # (7)
        right = 1.
        for b in beta: right *= 1 - b
        count['A'] += A; count['B'] += B; count['neither'] += not (A or B)
        if A or B:
            assert P >= right - 1e-9, ('(4) fails', n, p, con); least = min(least, P / right)
        if B:                                                                                             # (8)
            I = [i for i in range(n) if exc[i]]; tot = 0.
            for m in range(len(I) + 1):
                for Q in itertools.combinations(I, m):
                    T = [x % n for i in Q for x in (i - 1, i, i + 1)]
                    if len(set(T)) < 3 * m: continue
                    z = mu(set(range(n)) - set(T), n, a, e)
                    for i in Q: z *= w[i]
                    tot += z
            assert abs(tot - 2 ** n * P) < 1e-9, (n, tot, 2 ** n * P)
            last = 1.
            for i in range(n): last *= a[(i + 1) % n] + w[i] / 4
            assert 2 ** n * P >= last - 1e-4
            pa = pb = 1.
            for x in a: pa *= x; pb *= 2 - x
            assert abs(mu(set(range(n)), n, a, e) - pa - pb) < 1e-3
    # the examples after Theorem 7.1
    p = [[.45, .45, .05, .05]] * 4
    con = [{(0, 0), (1, 1)}, {(3, 2)}, {(3, 2)}, {(3, 2)}]
    h = [sum(p[0][x] * p[0][y] for x, y in c) for c in con]
    assert abs(h[0] - .405) < 1e-12 and all(abs(x - .0025) < 1e-12 for x in h[1:])
    print(f'{number} systems, conditions {count}, least quotient of the two sides of (4): {least:.6f}, no violation')

if __name__ == '__main__': main()
