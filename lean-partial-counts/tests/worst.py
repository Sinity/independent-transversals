"""worst_row and jump, tested directly on explicit finite systems. Standard library, floating point.

A system is a list of rows, a row a list of masses with sum 2, and a set of conflicts. use(...) sums over all
choices. Three parts: random systems stay above the worst value, trees built here come close to it, and the
values on both sides of the jump.
"""
import random
from itertools import product
from math import exp, isclose, log, sqrt


def omega(t):
    root = sqrt(1 + 4 * t)
    if t / root <= log((1 + root) / 2):
        return 1 - 1 / root
    b = 1.0
    for _ in range(200000):
        c = exp(-1 / (1 / t + 2 * b))
        if abs(c - b) < 1e-15:
            break
        b = c
    return 2 * b / (1 / t + 2 * b)


def use(rows, bad, t, i):
    """Probability that row i is used, by enumeration of all choices."""
    n, tot, hit = len(rows), 0.0, 0.0

    def go(k, chosen, w):
        nonlocal tot, hit
        if k == n:
            tot += w
            hit += w * any(r == i for r, _ in chosen)
            return
        go(k + 1, chosen, w)
        for a, mass in enumerate(rows[k]):
            if mass and all((v, (k, a)) not in bad for v in chosen):
                go(k + 1, chosen + [(k, a)], w * t * mass)

    go(0, [], 1.0)
    return hit / tot


def check(rows, bad):
    for row in rows:
        assert isclose(sum(row), 2)
    for v in product(range(len(rows)), range(max(map(len, rows)))):
        if v[1] < len(rows[v[0]]):
            s = sum(rows[r][a] for r, a in {w for u, w in bad if u == v})
            assert s <= 1 + 1e-9


def random_system(rng, n, d):
    adj = {(r, a): set() for r in range(n) for a in range(2 * d)}
    pairs = [(p, q) for p in adj for q in adj if p[0] < q[0]]
    rng.shuffle(pairs)
    for p, q in pairs:
        if len(adj[p]) < d and len(adj[q]) < d:
            adj[p].add(q)
            adj[q].add(p)
    return [[1 / d] * (2 * d)] * n, {(p, q) for p in adj for q in adj[p]}


def tree(q, depth):
    """Root row with blocks of mass 1, each in conflict with the entrances of q trees."""
    rows, bad = [], set()

    def add(masses, blocks, depth):
        k = len(rows)
        rows.append(masses)
        if depth:
            for a in blocks:
                for _ in range(q):
                    c = add([1 / q, 1.0, 1 - 1 / q], (1, 2), depth - 1)
                    bad.update({((k, a), (c, 0)), ((c, 0), (k, a))})
        return k

    add([1.0, 1.0], (0, 1), depth)
    return rows, bad


rng, low = random.Random(3), 9.0
for n, d, count in ((3, 1, 40), (4, 1, 60), (5, 1, 60), (3, 2, 60), (4, 2, 12)):
    for _ in range(count):
        rows, bad = random_system(rng, n, d)
        check(rows, bad)
        for t in (1.0, 3.0, 3.5, 4.5, 4.6, 6.0):
            for i in range(n):
                p = use(rows, bad, t, i)
                assert p > omega(t)
                low = min(low, p - omega(t))
print(f"random systems: every row above the worst value, smallest excess {low:.4f}")

for q, depth in ((1, 1), (1, 2), (2, 1), (3, 1)):
    rows, bad = tree(q, depth)
    check(rows, bad)
    for t in (3.5, 5.0):
        beta = 1.0
        for _ in range(depth):
            beta = (1 + (1 / q) / (1 / t + (2 - 1 / q) * beta)) ** -q
        assert isclose(use(rows, bad, t, 0), 2 * beta / (1 / t + 2 * beta), rel_tol=1e-9)
print("trees by enumeration agree with the recursion used in Sharp.lean")

for t in (3.5, 4.5, 5.0, 6.0):
    q, beta = 10 ** 6, 1.0
    for _ in range(4000):
        beta = (1 + (1 / q) / (1 / t + (2 - 1 / q) * beta)) ** -q
    v = 2 * beta / (1 / t + 2 * beta)
    assert abs(v - omega(t)) < 1e-4, (t, v, omega(t))
print("large tree recursion is within 1e-4 of the infimum at t = 3.5, 4.5, 5, 6")
print("around the jump: ", *(f"{t}: {omega(t):.4f}" for t in (4.5371, 4.5372, 4.5375, 4.54, 6)))
assert omega(4.5371) > 0.67 and omega(4.5376) < 0.19
