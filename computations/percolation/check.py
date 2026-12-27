# Copyright 2026 Sinity
# SPDX-License-Identifier: Apache-2.0
"""Exact finite checks for When does an independent transversal survive?"""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import prod


def gap(k, m):
    c = F(1, 2)**k
    a, b = c*c, F(3, 4)**k
    x = (1-a)**2 - (b-a)**2
    y = (1-2*a)**2 - 2*(b-a)**2 + a
    u, v = (1-c)**2, (1-2*c)**2
    if k <= 5:
        assert x > u and y >= v
    else:
        assert x < u and y < v
    assert y-v == 2*(x-u)-a+2*a*a
    return 2*x**m-y**m, 2*u**m-v**m


def draw_masks(k):
    """One row has four equally likely vertices. Bits 1,2,4 are A,B,L."""
    count = Counter({0: 1})
    for _ in range(k):
        new = Counter()
        for a, n in count.items():
            for x in (1, 2, 4, 4):
                new[a | x] += n
        count = new
    assert sum(count.values()) == 4**k
    return count


def split_sample(k, m):
    """Use all legal local choices, including mixed orientations.
    The relation records which initial and final A indicators
    can occur in an open chain. Close it by taking the Boolean trace.
    """
    single = draw_masks(k)
    steps = Counter()
    for (a, na), (b, nb) in product(single.items(), repeat=2):
        pairs = [(x, y) for x, y in product((1, 2, 4), repeat=2)
                 if a & x and b & y and (x, y) != (4, 4)]
        rel = frozenset((prev, int(bool((x | y) & 1)))
                        for prev in (0, 1) for x, y in pairs
                        if not (prev and (x | y) & 2))
        steps[rel] += na * nb
    states = Counter({frozenset({(0, 0), (1, 1)}): 1})
    for _ in range(m):
        new = Counter()
        for (u, a), (v, b) in product(states.items(), steps.items()):
            w = frozenset((x, z) for x, y in u for t, z in v if y == t)
            new[w] += a*b
        states = new
    total = 4**(2*m*k)
    assert sum(states.values()) == total
    return F(sum(n for rel, n in states.items() if any(x == y for x, y in rel)), total)


def graph(m, split):
    """Uncompressed d=2 ring on m rows, with specified rows split."""
    assert m >= 2
    n = m + len(split)
    rows = [tuple(range(4*i, 4*i+4)) for i in range(n)]
    adj = [set() for _ in range(4*n)]

    def join(a, b):
        for x, y in product(a, b):
            assert x//4 != y//4
            adj[x].add(y)
            adj[y].add(x)

    A, B = [], []
    j = m
    for i, row in enumerate(rows[:m]):
        if i in split:
            A.append((row[0], rows[j][0]))
            B.append((row[1], rows[j][1]))
            join(row[2:], rows[j][2:])
            j += 1
        else:
            A.append(row[:2])
            B.append(row[2:])
    for i in range(m):
        join(A[i-1], B[i])
    assert all(len(a) == 2 for a in adj)
    return rows, adj


def blockers(m, split):
    rows, adj = graph(m, split)

    def exists(i, forbidden):
        if i == len(rows):
            return True
        return any(v not in forbidden and exists(i+1, forbidden | adj[v])
                   for v in rows[i])

    # In the d=2 model a minimum blocker has four labels. Check all smaller sizes too.
    return [sum(not exists(0, set(missing))
                for missing in combinations(range(len(adj)), k)) for k in range(5)]


def forest():
    # A three-row path. The central label 0 conflicts with one label in each leaf.
    # Enumerate support masks for Poisson retention (per label p=1/2) and
    # heterogeneous lists of lengths 2,3,4 drawn with replacement.
    links = ({(0, 0), (1, 0), (1, 1), (2, 2)}, {(0, 0), (2, 1), (3, 1), (3, 2)})
    for x in range(4):
        assert sum(a == x for e in links for a, _ in e) <= 2
        assert all(sum(b == x for _, b in e) <= 2 for e in links)

    def masks(k):
        if not k:
            return [(s, F(1, 16)) for s in range(16)]
        hist = Counter(sum(1 << x for x in set(draws))
                       for draws in product(range(4), repeat=k))
        return [(s, F(n, 4**k)) for s, n in hist.items()]

    def success(s, t, u):
        return any((s >> x) & 1 and
                   all(any((a >> y) & 1 and (x, y) not in e
                           for y in range(4)) for a, e in zip((t, u), links))
                   for x in range(4))

    for ks in [(0, 0, 0), (2, 3, 4)]:
        prob = sum(p*q*r for (s, p), (t, q), (u, r) in product(*map(masks, ks))
                   if success(s, t, u))
        qs = [1-F(1, 2)**k if k else F(3, 4) for k in ks]
        bs = [2*q-1 if k else q*q for k, q in zip(ks, qs)]
        assert prob >= 2*prod(qs)-prod(bs)
        print("Forest", ks, prob, "ring", 2*prod(qs)-prod(bs))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    forest()
    assert 2*F(81, 64)**8-F(1, 2)**16 > 12
    for k in range(1, 11):
        for m in range(2, 9):
            p, ring = gap(k, m)
            assert p == split_sample(k, m)
            reverse = k >= 7 or (k == 6 and m >= 5)
            assert (p < ring if reverse else p > ring)
            if (k, m) in ((6, 5), (7, 2)):
                print("Split pairs", m, "draws", k, "gap", p-ring)
    for m in range(2, 8):
        assert blockers(m, set()) == [0]*4 + [m*m]
        n = m+1
        assert blockers(m, {0}) == [0]*4 + [n*n-2*n+3]
    assert blockers(2, {0, 1}) == [0]*4 + [8]
    print("All checks passed.")


if __name__ == "__main__":
    main()
