"""Tests of (6.7) (Section 7): a collection of systems, and random systems in which every label has
all its partners in one row, with strengths between 0 and 1. The other searches are in search.cpp.

Use: python3 tests.py [number of random systems, 300 if not given]       (standard library only)

All values are exact fractions, so a negative value would be a counterexample.
"""
import itertools
import random
import sys
from fractions import Fraction as Q

from systems import System, form_64, form_67, one_partner_row, random_free, random_system, ring

rng = random.Random(1)
FREE = [Q(1, 1000), Q(1, 100), Q(1, 10), Q(3, 10), Q(1), Q(5, 3), Q(3)]


def graph(n, d, edges):
    """n rows of 2d vertices, every vertex with mass 1/d."""
    edges = {tuple(sorted(e)) for e in edges}
    return System([[Q(1, d)] * (2 * d)] * n, {e: 1 for e in edges}).check()


def ring_edges(n, d):
    return [((i, a), ((i + 1) % n, b)) for i in range(n) for a in range(d) for b in range(d, 2 * d)]


def crossed(n, d, p):
    """A ring in which the halves of rows 0 and 1 are cut at p and exchanged crosswise."""
    first = [(0, a) for a in range(p)] + [(1, a) for a in range(d - p)]
    second = [(0, a) for a in range(p, d)] + [(1, a) for a in range(d - p, d)]
    halves = [(a, b) for a in range(d) for b in range(d, 2 * d)]
    return ([((i, a), (i + 1, b)) for i in range(2, n - 1) for a, b in halves]
            + [((2, b), x) for b in range(d, 2 * d) for x in first]
            + [((n - 1, a), x) for a in range(d) for x in second]
            + [((0, a), (1, b)) for a in range(d, 2 * d) for b in range(d, 2 * d)])


def nested(n):
    """d = 2. The first two vertices of row j are joined to vertices in both rows before it."""
    left = {1: [(0, 0), (0, 1)]}
    for j in range(2, n):
        left[j] = [(j - 2, 2 if j == 2 else 3), (j - 1, 2)]
    return [(x, (j, b)) for j in left for x in left[j] for b in (0, 1)]


def six_rows():
    return ([((x, 3), ((x + 3) % 6, b)) for x in range(6) for b in (1, 2)]
            + [((x, 1), ((x + 3) % 6, 2)) for x in range(6)]
            + [((x, 0), ((x + 2) % 6, 0)) for x in range(6)])


def seven_rows():
    return ([((6, i), (i, a)) for i in range(6) for a in range(3)]
            + [((i, a), ((i + 1) % 6, b)) for i in range(6) for a in range(3) for b in (3, 4)])


def all_linked():
    """Five rows with d = 2; every two rows are joined by one edge."""
    return [((i, j - 1), (j, i)) for i, j in itertools.combinations(range(5), 2)]


def one_poor():
    return ([((0, 1), (1, 3)), ((0, 1), (2, 3))]
            + [((1, i), (2, j)) for i in range(3) for j in range(3) if i != j])


COLLECTION = (
    [('ring, %d rows' % n, ring(n)) for n in (3, 4, 5, 6, 8)]
    + [('ring without one edge, d = 2', graph(5, 2, ring_edges(5, 2)[1:])),
       ('ring without matchings, d = 3',
        graph(5, 3, [e for e in ring_edges(5, 3) if e[0][1] != e[1][1] - 3])),
       ('two rings of three rows', graph(6, 1, ring_edges(3, 1) + [
           ((i + 3, a), (j + 3, b)) for (i, a), (j, b) in ring_edges(3, 1)])),
       ('six rows, d = 2', graph(6, 2, six_rows()))]
    + [('crossed ring %d, %d, %d' % c, graph(c[0], c[1], crossed(*c)))
       for c in ((4, 2, 1), (5, 2, 1), (4, 3, 1))]
    + [('seven rows, d = 3', graph(7, 3, seven_rows())),
       ('four rows, one vertex with few edges', graph(4, 2, one_poor())),
       ('five rows, all linked', graph(5, 2, all_linked()))]
    + [('nested, %d rows' % n, graph(n, 2, nested(n))) for n in (4, 6, 8, 9)])


def collection():
    for name, system in COLLECTION:
        n = len(system.rows)
        points = FREE if n < 8 else FREE[1::2]
        values = []
        for z in [[t] * n for t in points] + [random_free(rng, n) for _ in range(4 if n < 8 else 1)]:
            count, parts = system.counts(z)
            # divided by the sum of s^2 Z_r, as in search.cpp
            values.append(form_67(z, count, parts)
                          / sum((t * t + 4 * t) * c for t, c in zip(z, parts)))
        assert min(values) >= 0
        print('%-38s least value of (6.7), relative: %.3g' % (name, min(values)), flush=True)


def one_row(number):
    least = []
    for _ in range(number):
        n = rng.choice((3, 4, 5))
        k = rng.choice((2, 3, 4)) if n < 5 else rng.choice((2, 3))
        system = random_system(rng, n, k, one_partner_row(rng, n, k), strengths=True)
        z = random_free(rng, n)
        count, parts = system.counts(z)
        least.append(form_67(z, count, parts)
                     / sum((t * t + 4 * t) * c for t, c in zip(z, parts)))
        assert form_64(z, count, parts) >= 0
    assert min(least) >= 0
    print('%d random systems, partners in one row, with strengths: least value %.3g'
          % (number, min(least)))


if __name__ == '__main__':
    collection()
    one_row(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
    print('no negative value')
