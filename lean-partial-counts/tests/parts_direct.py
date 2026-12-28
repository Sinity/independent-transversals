"""three_eq_iff_parts and four_eq_iff_parts on all graphs with rows of two vertices and at most one
neighbour outside the row (d = 1), n = 3 to 6 rows (k = 3) and n = 5, 6 (k = 4). For n = 6 only the
perfect matchings and the graphs with one edge removed from them are used.

Components of rows: saturated with two rows is a pair, saturated with at least three rows a ring.
"""
from itertools import combinations


def matchings(vs, perfect):
    if not vs:
        yield ()
        return
    p, rest = vs[0], vs[1:]
    if not perfect:
        yield from matchings(rest, perfect)
    for i, q in enumerate(rest):
        if q // 2 != p // 2:
            for m in matchings(rest[:i] + rest[i + 1:], perfect):
                yield ((p, q),) + m


def count(n, k, m):
    bad = set(m)
    tot = 0
    def go(r, left, chosen):
        nonlocal tot
        if left == 0:
            tot += 1
            return
        for s in range(r, n - left + 1):
            for v in (2 * s, 2 * s + 1):
                if all((u, v) not in bad for u in chosen):
                    go(s + 1, left - 1, chosen + [v])
    go(0, k, [])
    return tot


def components(n, m):
    c = list(range(n))
    for p, q in m:
        a, b = c[p // 2], c[q // 2]
        c = [a if x == b else x for x in c]
    return [c.count(x) for x in set(c)]


for n in range(3, 7):
    graphs = set(matchings(list(range(2 * n)), n == 6))
    if n == 6:
        graphs |= {tuple(e for e in m if e != f) for m in graphs for f in m[:1]}
    eq3 = eq4 = 0
    for m in graphs:
        full, comp = len(m) == n, components(n, m)
        e3 = 3 * count(n, 3, m) == 2 * n * (n - 2) * (2 * n - 5)
        assert e3 == (full and min(comp) >= 2)
        eq3 += e3
        if n >= 5:
            e4 = 6 * count(n, 4, m) == n * (n - 3) * (2 * n - 5) * (2 * n - 7)
            assert e4 == (full and min(comp) >= 3)
            eq4 += e4
    print(f"n={n}: {len(graphs)} graphs, equality k=3: {eq3}" + (f", k=4: {eq4}" if n >= 5 else ""))
