"""Direct check of total_ge, total_eq_iff and RowBound on small graphs. Rows of 2d vertices with weight 1/d,
at most d neighbours outside the row. T_k by enumeration, exact arithmetic at rational r with t = r^2 - r,
so that sqrt(1 + 4t) = 2r - 1. Standard library only."""
import random
from fractions import Fraction as F
from itertools import product

def values(n, d, adj):
    """Total weights of legal sets by size, and by size with row i empty."""
    T, V = [0] * (n + 1), [[0] * (n + 1) for _ in range(n)]
    def go(row, chosen, used):
        if row == n:
            T[len(chosen)] += 1
            for i in range(n):
                if i not in used:
                    V[i][len(chosen)] += 1
            return
        go(row + 1, chosen, used)
        for a in range(2 * d):
            x = (row, a)
            if not any(y in adj[x] for y in chosen):
                go(row + 1, chosen + [x], used | {row})
    go(0, [], frozenset())
    w = [F(1, d ** k) for k in range(n + 1)]
    return [t * c for t, c in zip(T, w)], [[t * c for t, c in zip(v, w)] for v in V]

def is_ring(n, d, adj):
    """One ring of n rows: every row has two halves in complete conflict with halves of two other rows."""
    nb = {}
    for i in range(n):
        classes = {}
        for a in range(2 * d):
            s = adj[i, a]
            if len(s) != d or len({y[0] for y in s}) != 1:
                return False
            classes.setdefault(next(iter(s))[0], set()).add(frozenset(s))
        if len(classes) != 2 or any(len(c) != 1 for c in classes.values()):
            return False
        nb[i] = set(classes)
    seen, todo = {0}, [0]
    while todo:
        for j in nb[todo.pop()] - seen:
            seen.add(j); todo.append(j)
    return len(seen) == n

def empty(n, d):
    return {(i, a): set() for i in range(n) for a in range(2 * d)}

def join(adj, x, y):
    adj[x].add(y); adj[y].add(x)

def rings(n, d, parts):
    adj, start = empty(n, d), 0
    order = random.sample(range(n), n)
    for p in parts:
        rows = order[start:start + p]; start += p
        for k in range(p if p > 1 else 0):
            for a, b in product(range(d), range(d, 2 * d)):
                join(adj, (rows[k], a), (rows[(k + 1) % p], b))
    return adj

def randgraph(n, d):
    adj = empty(n, d)
    pairs = [(x, y) for x in adj for y in adj if x[0] < y[0]]
    random.shuffle(pairs)
    for x, y in pairs:
        if len(adj[x]) < d and len(adj[y]) < d:
            join(adj, x, y)
    return adj

random.seed(5)
cases = [(n, d, randgraph(n, d)) for n, d, m in ((3, 1, 60), (4, 1, 60), (5, 1, 60), (3, 2, 60), (4, 2, 40)) for _ in range(m)]
for parts in ((3,), (4,), (5,), (6,), (2, 2), (2, 3), (3, 3), (2, 4), (1, 3), (1, 1, 2)):
    for d in (1, 2):
        if sum(parts) * d <= 8:
            cases.append((sum(parts), d, rings(sum(parts), d, parts)))
ties = 0
for n, d, adj in cases:
    T, V = values(n, d, adj)
    ring = is_ring(n, d, adj)
    ties += ring
    for r in (F(11, 10), F(3, 2), F(2), F(23, 10)):          # t = 0.11, 0.75, 2, 2.99
        t = r * r - r
        q = sum(c * t ** k for k, c in enumerate(T))
        a, b = r ** (2 * n), (r - 1) ** (2 * n)
        assert q >= a + b and (q == a + b) == ring
        for v in V:
            assert sum(c * t ** k for k, c in enumerate(v)) * (2 * r - 1) * (a + b) <= (a - b) * q
        assert sum(sum(c * t ** k for k, c in enumerate(v)) for v in V) == sum((n - k) * c * t ** k for k, c in enumerate(T))
print(len(cases), "systems at 4 activities,", ties, "rings, equality only there")
