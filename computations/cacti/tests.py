"""Exact tests of the lemmas on random systems. No proof uses them.

Every row has four labels of mass 1/2, and every label has at most two conflicts,
so its load is at most 1. Logarithms in (6.1) and Lemma 6.2 are floating-point numbers.
"""
import math
import random
from fractions import Fraction as F

random.seed(5)


def system(n, edges):
    """A random system on the graph: the set of conflicts of each label (row, i)."""
    adj = {(r, i): set() for r in range(n) for i in range(4)}
    pairs = [((u, i), (v, j)) for u, v in edges for i in range(4) for j in range(4)]
    random.shuffle(pairs)
    p = random.choice((.4, .8, 1, 1, 1))
    for x, y in pairs:
        if random.random() < p and len(adj[x]) < 2 and len(adj[y]) < 2:
            adj[x].add(y)
            adj[y].add(x)
    return adj


def count(rows, adj, label=None):
    """The mass of the choices on the rows, or of the extensions of a label into them."""
    rows = list(rows)

    def go(k, banned):
        if k == len(rows):
            return 1
        return sum(go(k + 1, banned | adj[rows[k], i]) for i in range(4) if (rows[k], i) not in banned)

    return F(go(0, frozenset(adj[label] if label else ())), 2 ** len(rows))


def load(x, rows, adj):
    return F(sum(y[0] in rows for y in adj[x]), 2)


def mean_log(values):
    return sum(math.log(v) for v in values) / 4


def branches(trials):
    """Lemmas 2.1 and 2.3: everything is below row 0. Also Corollary 2.4."""
    for _ in range(trials):
        edges, n, k = [], 1, 0
        while n < 6:
            v = random.randrange(n)
            m = random.choice((1, 1, 2, 3))      # an edge, or a cycle with m further rows
            new = list(range(n, n + m))
            edges += list(zip([v] + new, new))
            if m > 1:
                edges.append((new[-1], v))
                k += 1
            n += m
        adj = system(n, edges)
        degree = [sum(r in e for e in edges) for r in range(n)]
        below = sum(d == 1 for d in degree[1:])
        for i in range(4):
            g, t = count(range(1, n), adj, (0, i)), load((0, i), range(1, n), adj)
            assert g >= F(3, 4) * (2 - t) and g >= (2 - t) * F(2) ** (below - 1 - 2 * k)
        leaves = degree.count(1)
        r = random.randrange(n)
        assert count([v for v in range(n) if v != r], adj) >= F(2) ** (leaves - 1 - 2 * k)


def one_cycle(trials):
    """Lemma 4.1, (4.1) and (4.3)."""
    for _ in range(trials):
        c, b = random.choice((3, 3, 4, 5)), random.randint(0, 3)
        n, lam = c + b, F(3, 4) if c == 3 else 1
        parent = {v: random.randrange(v) for v in range(c, n)}
        edges = [(i, (i + 1) % c) for i in range(c)] + [(p, v) for v, p in parent.items()]
        adj = system(n, edges)
        leaves = sum(sum(v in e for e in edges) == 1 for v in range(n))
        assert count(range(n), adj) >= 2 + lam * b

        def top(v):
            return v if v < c else top(parent[v])

        u = [count([v for v in range(n) if top(v) == p], adj) - 2 for p in range(c)]
        for r in range(n):
            z = count([v for v in range(n) if v != r], adj)
            if r < c:
                assert z >= c - 1 + sum(u[p] * max(1, min((p - r) % c, (r - p) % c) - 1) for p in range(c))
            else:
                part = {r}
                for v in range(r + 1, n):
                    if parent[v] in part:
                        part.add(v)
                s = len(part)
                assert z >= max(F(2) ** (leaves - 3), (2 + lam * (b - s)) * (1 if s == 1 else max(2, s - 1)))


def tails(trials):
    """Lemmas 3.1 and 6.2."""
    for _ in range(trials):
        j = random.randint(1, 5)
        adj = system(j + 1, [(i, i + 1) for i in range(j)])
        s = [load((0, i), {1}, adj) for i in range(4)]
        g = [count(range(1, j + 1), adj, (0, i)) for i in range(4)]
        assert all(a >= 2 - x and a >= 1 + (j - 1) * (1 - x) for a, x in zip(g, s))
        f = 2 if j == 1 else 2 * math.sqrt(j - 1)
        assert 4 ** float(sum(s) / 4) * math.exp(mean_log(g)) >= f - 1e-9


def subdivisions(trials):
    """(6.1) for two outer rows and one to three edges; the factors come from tails of one row."""
    for _ in range(trials):
        m, n, edges, tail = random.randint(1, 3), 2, [], {}
        for _ in range(m):
            k = random.randint(1, 2)
            path = [0, *range(n, n + k), 1]
            edges += list(zip(path, path[1:]))
            n += k
        core = range(n)
        for i in (0, 1):
            if n < 8 and random.random() < .7:
                edges.append((i, n))
                tail[i] = n
                n += 1
        adj = system(n, edges)
        bound = 2.0 ** (m - 2)
        for i in (0, 1):
            bound *= 4 ** float(1 - sum(load((i, a), core, adj) for a in range(4)) / 4)
            if i in tail:
                bound *= math.exp(mean_log([count([tail[i]], adj, (i, a)) for a in range(4)]))
        assert count(range(n), adj) >= bound - 1e-9


if __name__ == "__main__":
    for test, trials in ((branches, 400), (one_cycle, 700), (tails, 1500), (subdivisions, 500)):
        test(trials)
        print(f"{test.__name__}: {trials} random systems, no violation")
