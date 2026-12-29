"""Exact tests of the lemmas on random systems. No proof uses them.

Every row has four labels of mass 1/2, and every label has at most two conflicts,
so its load is at most 1. Logarithms in (8.2) and Lemma 8.2 are floating-point numbers.
"""
import math
import random
import sys
from fractions import Fraction as F

random.seed(7)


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


def halves(n, edges):
    """As system(), but each row has two labels of mass 1, written as two equal ones each.

    These systems, and the rings among them, give equality in many of the bounds.
    """
    adj = {(r, i): set() for r in range(n) for i in range(4)}
    pairs = [((u, i), (v, j)) for u, v in edges for i in (0, 2) for j in (0, 2)]
    random.shuffle(pairs)
    for (u, i), (v, j) in pairs:
        if not adj[u, i] and not adj[v, j]:
            for a in (i, i + 1):
                for b in (j, j + 1):
                    adj[u, a].add((v, b))
                    adj[v, b].add((u, a))
    return adj


def draw(n, edges):
    return random.choice((system, system, halves))(n, edges)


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


def link(u, v, adj):
    return F(sum(y[0] == v for i in range(4) for y in adj[u, i]), 4)


def even(k):
    return k + k % 2


def mean_log(values):
    return sum(math.log(v) for v in values) / 4


def degrees(n, edges):
    return [sum(r in e for e in edges) for r in range(n)]


def trees(trials):
    """Lemmas 2.1, 2.2, 5.3 and 6.1."""
    for _ in range(trials):
        n = random.randint(3, 7)
        edges = [(random.randrange(v), v) for v in range(1, n)]
        adj = draw(n, edges)
        z, e = count(range(n), adj), sum(link(u, v, adj) for u, v in edges)
        deg = degrees(n, edges)
        leaves = deg.count(1)
        assert z >= 2 * n - e >= even(n)
        assert z >= F(2) ** (leaves - 2) * max(4, 2 * n - e - 2 * (leaves - 2))
        p, q = edges[-1]                      # q is the last row, a leaf
        old, x = count(range(n - 1), adj), link(p, q, adj)
        assert z >= old + (2 - x)
        if deg[p] <= 2:
            assert z >= max(1, 2 - x) * old
        assert sum(1 / count([v for v in range(n) if v != r], adj) for r in range(n)) <= 1


def branches(trials):
    """Lemmas 5.1 and 5.3: everything is below row 0. Also Corollary 5.4."""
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
        adj = draw(n, edges)
        deg = degrees(n, edges)
        below = sum(d == 1 for d in deg[1:])
        for i in range(4):
            g, t = count(range(1, n), adj, (0, i)), load((0, i), range(1, n), adj)
            assert g >= F(3, 4) * (2 - t) and g >= (2 - t) * F(2) ** (below - 1 - 2 * k)
        leaves = deg.count(1)
        r = random.randrange(n)
        assert count([v for v in range(n) if v != r], adj) >= F(2) ** (leaves - 1 - 2 * k)


def one_cycle(trials):
    """Corollary 5.2, Lemma 6.2, (6.2), (6.5), (6.7) and Theorem 6.3."""
    for _ in range(trials):
        c, b = random.choice((3, 3, 4, 5)), random.randint(0, 4)
        n, eta = c + b, F(3, 4) if c == 3 else 1
        parent = {v: random.randrange(v) for v in range(c, n)}
        ring = [(i, (i + 1) % c) for i in range(c)]
        trees = [(p, v) for v, p in parent.items()]
        edges = ring + trees
        adj = draw(n, edges)
        z = count(range(n), adj)
        leaves = degrees(n, edges).count(1)
        inner = sum(link(p, v, adj) for p, v in trees if p >= c)
        out = [sum(link(p, v, adj) for p, v in trees if p == i) for i in range(c)]
        h = sum(out)
        e_c = sum(link(u, v, adj) for u, v in ring)
        f = [2 - link(i, (i - 1) % c, adj) - link(i, (i + 1) % c, adj) - out[i] for i in range(c)]
        y = sum(f)
        assert y + h == 2 * (c - e_c)
        assert count(range(c), adj) >= 2 + y + h
        x, i = random.randrange(n), random.randrange(4)
        assert count([v for v in range(n) if v != x], adj, (x, i)) >= eta
        assert z >= 2 + eta * (2 * b - inner) >= 2 + eta * even(b)
        if c == 3 and sum(p < 3 for p in parent.values()) >= 2:
            assert z >= F(11, 5) + F(3, 4) * (2 * b - inner)
        factor = 1 + math.prod(link(u, v, adj) for u, v in ring)
        assert z >= factor * 2 ** leaves
        total = 0
        for r in range(n):
            zr = count([v for v in range(n) if v != r], adj)
            total += 1 / zr
            if r < c:
                assert count([v for v in range(c) if v != r], adj) >= c + y / 2 - f[r] + h / 2 - out[r]
                if c >= 4:
                    nu = sum(((r + s) % c) in parent.values() for s in (1, -1))
                    assert zr >= F(2) ** (leaves - nu) * max(4, even(n - 1) - 2 * (leaves - nu))
                elif b:
                    assert zr >= max(even(b + 2), 2 ** leaves)
            else:
                part = {r}
                for v in range(r + 1, n):
                    if parent[v] in part:
                        part.add(v)
                s = len(part)
                assert zr >= (2 + eta * even(b - s)) * max(1, even(s - 1))
                assert zr >= factor * 2 ** (leaves - (s == 1))
        assert total <= 1
        if b and all(link(u, v, adj) > 0 for u, v in edges):
            assert total < 1


def tails(trials):
    """Lemmas 7.1 and 8.2."""
    for _ in range(trials):
        j = random.randint(1, 5)
        adj = draw(j + 1, [(i, i + 1) for i in range(j)])
        s = [load((0, i), {1}, adj) for i in range(4)]
        g = [count(range(1, j + 1), adj, (0, i)) for i in range(4)]
        assert all(a >= 2 - x and a >= 1 + (j - 1) * (1 - x) for a, x in zip(g, s))
        f = 2 if j == 1 else 2 * math.sqrt(j - 1)
        assert 4 ** float(sum(s) / 4) * math.exp(mean_log(g)) >= f - 1e-9


def subdivisions(trials):
    """(8.2) for two outer rows and one to three edges; the factors come from tails of one row."""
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
        adj = draw(n, edges)
        bound = 2.0 ** (m - 2)
        for i in (0, 1):
            bound *= 4 ** float(1 - sum(load((i, a), core, adj) for a in range(4)) / 4)
            if i in tail:
                bound *= math.exp(mean_log([count([tail[i]], adj, (i, a)) for a in range(4)]))
        assert count(range(n), adj) >= bound - 1e-9


if __name__ == "__main__":
    tests = {'trees': (trees, 700), 'branches': (branches, 300), 'one_cycle': (one_cycle, 400),
             'tails': (tails, 1500), 'subdivisions': (subdivisions, 400)}
    for name in sys.argv[1:] or tests:
        test, trials = tests[name]
        test(trials)
        print(f"{name}: {trials} random systems, no violation")
