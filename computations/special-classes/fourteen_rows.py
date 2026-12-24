"""Theorem A.2 of "When are there at least 2d^n independent transversals?": 14 rows, game value 0. Exact fractions.

Usage: python3 fourteen_rows.py
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

points = range(4)
edges = list(combinations(points, 2))
matchings = [frozenset((e, tuple(p for p in points if p not in e))) for e in edges[:3]]
rows = [('m', m) for m in matchings] + [('e', e) for e in edges] + [('p', p) for p in points] + [('last', 0)]
masses = {'m': {'x': F(2)}, 'e': {'B': F(1, 2), 'A': F(3, 2)}, 'p': {"B'": F(1), "A'": F(1)}, 'last': {'y': F(2)}}
strengths = {('x', 'B'): F(1, 2), ('x', 'A'): F(1, 6), ('A', "B'"): F(2, 9), ('A', "A'"): F(1, 9), ("A'", 'y'): F(1, 4)}


def linked(r, s):
    (a, u), (b, v) = r, s
    return (a, b) == ('m', 'e') and v in u or (a, b) == ('e', 'p') and v in u or (a, b) == ('p', 'last')


def strength(r, a, s, b):
    if linked(s, r):
        r, a, s, b = s, b, r, a
    return strengths.get((a, b), F(0)) if linked(r, s) else F(0)


def load(r, a, s):
    return sum(m * strength(r, a, s, b) for b, m in masses[s[0]].items())


def game(order):
    """The value D: the opponent removes the most valuable labels first."""
    send = {(r, a): {s: load(r, a, s) for s in order if s != r} for r in order for a in masses[r[0]]}

    @lru_cache(None)
    def value(t, budgets):
        if t == len(order):
            return F(1)
        r, left, total = order[t], budgets[0], F(0)
        later = [(value(t + 1, tuple(R + send[r, a][s] for R, s in zip(budgets[1:], order[t + 1:]))), m)
                 for a, m in masses[r[0]].items()]
        for v, m in sorted(later, reverse=True):
            gone = min(m, left)
            left -= gone
            total += (m - gone) * v
        return total
    return value(0, (F(0),) * len(order))


def count(t=0, chosen=()):
    if t == len(rows):
        return F(1)
    total = F(0)
    for a, m in masses[rows[t][0]].items():
        for s, b in chosen:
            m *= 1 - strength(rows[t], a, s, b)
        total += m * count(t + 1, chosen + ((rows[t], a),))
    return total


assert all(sum(masses[r[0]].values()) == 2 for r in rows)
assert all(sum(load(r, a, s) for s in rows if s != r) == 1 for r in rows for a in masses[r[0]])
print("rows:", len(rows), " all loads are 1")
print("game, order of the levels:", game(rows))
print("game, reverse order:", float(game(rows[::-1])))
Z = count()
print("Z =", Z, "=", float(Z))
