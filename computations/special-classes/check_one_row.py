"""Exact checks for Section 10 of "When are there at least 2d^n independent transversals?".

Random graphs with 2d labels in every row; counts by listing all choices.
1. four rows, at most d neighbours: the product of the numbers N_v over any row is at least d^(3*2d);
2. one row and groups of three rows, or forests, with at most d neighbours of a label of the row in every group;
3. forests of rows with at most d neighbours on each link, with random integer weights w:
   (weighted count)^(2d) >= (2 d^n)^(2d) * product of all weights;
4. the lower bounds for Z_v used in the proof of Theorem 10.1.
Usage: python3 check_one_row.py [cases per test] [seed]
"""
import random
import sys
from fractions import Fraction as F
from itertools import product
from math import log, prod


def link(adj, room, i, j, d, tries, group=None, cap=None):
    """Add random conflicts between rows i and j. room[v] is the number of neighbours v may still get."""
    for _ in range(tries):
        u, v = (i, random.randrange(2 * d)), (j, random.randrange(2 * d))
        if v in adj[u] or room[v] == 0:
            continue
        if cap is None:
            if room[u] == 0:
                continue
            room[u] -= 1
        else:
            if cap.get((u, group), d) == 0:
                continue
            cap[u, group] = cap.get((u, group), d) - 1
        room[v] -= 1
        adj[u].add(v)
        adj[v].add(u)


def ring(adj, rows, d):
    for a, b in zip(rows, rows[1:] + rows[:1]):
        for x, y in product(range(d), repeat=2):
            adj[a, x].add((b, d + y))
            adj[b, d + y].add((a, x))


def through(adj, rows, d, banned, weight=None):
    """Weighted number of independent choices from the rows, without the labels in banned."""
    if not rows:
        return 1
    i, rest = rows[0], rows[1:]
    return sum((weight[i, x] if weight else 1) * through(adj, rest, d, banned | adj[i, x], weight)
               for x in range(2 * d) if (i, x) not in banned)


def fresh(rows, d):
    adj = {(i, x): set() for i in rows for x in range(2 * d)}
    return adj, {v: d for v in adj}


def four_rows(d):
    adj, room = fresh(range(4), d)
    if random.random() < .3:
        order = [0, 1, 2, 3]
        random.shuffle(order)
        ring(adj, order, d)
        for u in list(adj):                       # delete some conflicts, then add others
            for v in list(adj[u]):
                if random.random() < .1:
                    adj[u].discard(v)
                    adj[v].discard(u)
        room = {v: d - len(adj[v]) for v in adj}
    pairs = [(i, j) for i in range(4) for j in range(i)]
    for _ in range(12):
        link(adj, room, *random.choice(pairs), d, random.randrange(1, 6 * d))
    least = None
    for r in range(4):
        rest = [i for i in range(4) if i != r]
        counts = [through(adj, rest, d, adj[r, x]) for x in range(2 * d)]
        q = F(prod(counts), d ** (6 * d))
        assert q >= 1, (adj, r)
        least = q if least is None else min(least, q)
        load = [F(len(adj[r, x]), d) for x in range(2 * d)]
        mean = sum(load) / (2 * d)
        for s, c in zip(load, counts):
            assert F(c, d ** 3) >= (2 - s) * (1 + mean - s)
    return least


def hub(d, shapes):
    """Row 0 and groups; a shape is (number of rows, set of links inside the group)."""
    total = 1 + sum(k for k, _ in shapes)
    adj, room = fresh(range(total), d)
    cap, first, counts = {}, 1, [1] * (2 * d)
    for g, (k, links) in enumerate(shapes):
        rows = list(range(first, first + k))
        first += k
        todo = [(rows[a], rows[b]) for a, b in links] + [(0, j) for j in rows]
        for _ in range(4 * len(todo)):
            i, j = random.choice(todo)
            if i == 0:
                link(adj, room, 0, j, d, random.randrange(1, 6 * d), g, cap)
            else:
                link(adj, room, i, j, d, random.randrange(1, 6 * d))
        part = [through(adj, rows, d, adj[0, x]) for x in range(2 * d)]
        load = [F(sum(v[0] in rows for v in adj[0, x]), d) for x in range(2 * d)]
        mean = sum(load) / (2 * d)
        for x in range(2 * d):
            z, s = F(part[x], d ** k), load[x]
            if k == 2:
                assert z >= 2 + mean - 2 * s
            elif k == 3:
                assert z >= (2 - s) * (1 + mean - s)
            else:
                assert z >= 2 - s                 # a tree of at least four rows
            counts[x] *= part[x]
    q = F(prod(counts), d ** (2 * d * (total - 1)))
    assert q >= 1
    assert sum(counts) >= 2 * d ** total
    return q


def forest(d, n):
    adj, _ = fresh(range(n), d)
    for j in range(1, n):
        if random.random() < .9:
            room = {v: d for v in adj}            # a new allowance for every link
            link(adj, room, random.randrange(j), j, d, random.randrange(1, 12 * d))
    w = {v: random.choice((1, 1, 2, 3, 7, 40)) for v in adj}
    q = F(through(adj, list(range(n)), d, frozenset(), w) ** (2 * d),
          (2 * d ** n) ** (2 * d) * prod(w.values()))
    assert q >= 1
    return q


if __name__ == "__main__":
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    f = lambda s: (1 - s) * log(2 + 2 * s) + s * log(s)
    h = lambda s: (1 - s) * log(2 + s) + s * log(s)
    assert min(min(f(k / 1000), h(k / 1000)) for k in range(1, 1001)) > -1e-12
    print("four rows, least product / bound:", float(min(four_rows(random.choice((1, 2, 2, 3))) for _ in range(cases))))
    triangle, pair, single = (3, [(0, 1), (0, 2), (1, 2)]), (2, [(0, 1)]), (1, [])
    path, star = (4, [(0, 1), (1, 2), (2, 3)]), (4, [(0, 1), (0, 2), (0, 3)])
    print("one row and groups:", float(min(
        hub(random.choice((1, 2, 2)), [random.choice((triangle, pair, single, path, star))
                                       for _ in range(random.randrange(1, 4))]) for _ in range(cases))))
    print("weighted forests, d per link:", float(min(forest(random.choice((1, 2)), random.randrange(1, 6)) for _ in range(cases))))
