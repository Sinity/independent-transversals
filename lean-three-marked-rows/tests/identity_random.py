"""Theorem 1.2 from the definitions, on random half-row matchings with random names of rows and labels.

F and the values of the terms are computed from the conflicts of each system, without types of hosts.
The coefficients are those of the Lean theorem: value = mean over orders of the rows and draws.
"""
import random
from fractions import Fraction as Q
from itertools import product
from math import factorial

import sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
sys.dont_write_bytecode = True
from identity_data import terms


def value(rows, links, marks, mate):
    """Mean of the term: a random injection of its rows, uniform independent draws."""
    k, m = len(rows), len(set(rows))
    links = set(links)

    def go(i, place, x):
        if i == k:
            return 1
        r, tot = rows[i], 0
        for h in ([place[r]] if r in place else [h for h in range(8) if h not in place.values()]):
            for b in (0, 1):
                p = (h, b)
                if i in marks and p in mate:
                    continue
                if all((mate.get(p) == x[j]) == ((j, i) in links) for j in range(i)):
                    tot += go(i + 1, {**place, r: h}, x + [p])
        return tot

    return Q(go(0, {}, []) * factorial(8 - m), factorial(8) * 2**k)


rng, T = random.Random(7), terms()
assert len(T) == 19 and max(len(t[4]) for t in T) == 3 and max(len(t[2]) + len(t[4]) for t in T) == 8
seen = set()
for trial in range(60):
    ports = [(h, b) for h in range(8) for b in (0, 1)]
    rng.shuffle(ports)
    mate, want = {}, rng.randint(2, 8)
    while ports and len(mate) < 2 * want:
        p = ports.pop()
        q = next((q for q in ports if q[0] != p[0]), None)
        if q:
            ports.remove(q)
            mate[p], mate[q] = q, p
    F = sum(all(mate.get((h, v[h])) != (mate[h, v[h]][0], v[mate[h, v[h]][0]]) for h in range(8) if (h, v[h]) in mate)
            for v in product((0, 1), repeat=8))
    s = 0
    for q, _, rows, links, marks in T:
        m, k = len(set(rows)), len(rows)
        a = q * 2**k * factorial(8) / factorial(8 - m)
        s += a * value(rows, links, marks, mate)
    assert F - 2 == s, (mate, F, s)
    seen.add(F)
print("identity holds on 60 random matchings, values of F:", sorted(seen))
