"""Tests the examples, formulas and theorems of the paper on small systems, in exact fractions.

Use: python3 check_formulas.py       (standard library only)

The tests are a protection against misprints. No proof in the paper uses them.
"""
import itertools
import math
import random
from fractions import Fraction as Q

from systems import (System, form_64, form_67, one_partner_row, random_free, random_system, ring)

rng = random.Random(1)


def matchings(pairs):
    if not pairs:
        yield []
        return
    first, rest = pairs[0], pairs[1:]
    yield from matchings(rest)
    for m in matchings([p for p in rest if not set(p) & set(first)]):
        yield [first] + m


def signed(rows, e, u):
    """The signed sum over matchings: mu of Lemma 4.2 (all u = 2) and of Section 6.5."""
    pairs = [p for p in itertools.combinations(rows, 2) if e[p[0]][p[1]]]
    return sum(math.prod(-e[i][j] for i, j in m)
               * math.prod(u[r] for r in rows if all(r not in p for p in m))
               for m in matchings(pairs))


def without(rows, r):
    return [i for i in rows if i != r]


def second(system):
    count, parts = system.counts()
    assert min(parts) > 0
    return sum(Q(1) / c for c in parts)


def figure_1():
    pairs = ['a1b1', 'a1b2', 'a2b2', 'a3b3', 'a4b3', 'a4c4', 'b1c1', 'b4c3', 'b4c4']
    label = lambda s: ('abc'.index(s[0]), int(s[1]) - 1)
    system = System([[Q(1, 2)] * 4] * 3, {(label(p[:2]), label(p[2:])): 1 for p in pairs}).check()
    assert system.counts()[0] * 8 == 31
    print('Figure 1: 31 choices')


def figure_2():
    half = Q(1, 2)
    system = System([[1, 1], [1, half, half], [1, half, half], [Q(1), Q(1)]],
                    {((0, 0), (1, 0)): 1, ((0, 1), (2, 0)): 1,
                     ((1, 1), (3, 0)): 1, ((2, 1), (3, 0)): 1}).check()
    for t in (Q(1, 100), Q(1, 10), Q(1), Q(5)):
        z = [t] * 4
        h, q = system.means(0, z)
        assert q - h * h > h * (2 - h) / 2 and form_64(z, *system.counts(z)) >= 0
    print('Figure 2: the bound for the variance fails in row r, (6.4) holds')


def examples():
    six = System([[Q(1, 3)] * 6] * 4,
                 {((i, a), (j, a)): 1 for i, j in itertools.combinations(range(4), 2)
                  for a in range(6)}).check()
    z = [Q(2, 5)] * 4
    e, u = six.links(), [Q(12, 5)] * 4
    assert e[0][1] == Q(2, 3)
    mu, parts = signed(range(4), e, u), [signed(without(range(4), r), e, u) for r in range(4)]
    print('Section 6.5, four rows: gamma %.3f, sum with gamma %.3f, left side of (6.4) %.3f'
          % (mu / parts[0], form_64(z, mu, parts), form_64(z, *six.counts(z))))

    def gamma(t, n):
        return math.sqrt(t * t + 4 * t) / math.tanh(n * math.acosh(1 + t / 2))

    for name, z in (('(ii)', [2.4, .001] * 2), ('(iii)', [.001, 3.] * 2)):
        count, parts = ring(4).counts(z)
        g = [count / c for c in parts]
        if name == '(ii)':
            value = sum(x - gamma(t, 4) ** 2 / x for x, t in zip(g, z))
        else:
            f = lambda x, t: x - (t * t + 4 * t) / x
            value = sum(f(x, t) - f(gamma(t, 4), t) for x, t in zip(g, z))
        assert value < 0
        print('Section 7, statement %s on a ring of four rows: %.3f' % (name, value))


def rings():
    for n in (3, 4, 5, 6):
        count, parts = ring(n).counts()
        assert count == 2 and set(parts) == {n}
        for _ in range(10):
            z = random_free(rng, n)
            count, parts = ring(n).counts(z)
            value = form_67(z, count, parts)
            assert value == 0 if len(set(z)) == 1 else value > 0
    print('rings: both inequalities are equalities; (6.7) is 0 for equal z')


def lemma_34():
    for _ in range(500):
        n = rng.randint(3, 8)
        x = [Q(rng.randint(0, 20), 10) for _ in range(n)]
        e = [min(x[k], 2 - x[k - 1]) if k else x[0] for k in range(n)]
        e[-1] = min(e[-1], 2 - e[0])
        e = [max(t, Q(0)) for t in e]
        assert all(e[k - 1] + e[k] <= 2 for k in range(n))
        total = 0
        for v in range(n):
            u = [1, Q(2)]
            for j in range(1, n - 1):
                u.append(2 * u[j] - e[(v + j) % n] * u[j - 1])
            total += 1 / u[n - 1]
        assert total <= 1
    print('Lemma 3.4: 500 cycles of link masses')


def all_systems():
    """Theorems 2.1, 2.2(b), 6.1, the identity (6.5), and (6.7) for at most three rows."""
    for _ in range(300):
        n = rng.choice((2, 3, 3, 4))
        system = random_system(rng, n, rng.choice((2, 3, 4) if n < 4 else (2, 3)))
        count, parts = system.counts()
        assert sum(Q(1) / c for c in parts) <= 1
        assert n > 3 or sum(count / c for c in parts) >= 2
        z = random_free(rng, n)
        count, parts = system.counts(z)
        star = 0
        for r in range(n):
            g = count / parts[r]
            h, q = system.means(r, z)
            assert g == z[r] + h
            term = q - h - z[r] * (2 - h)
            star += term / g
            assert (term + h * (2 - h) / 2 - (q - h * h)) / g == (
                g - (z[r] ** 2 + 4 * z[r]) / g) / 2
        assert star >= 0
        assert form_67(z, count, parts) >= 0
        if n == 2:
            (u, v), k = [t + 2 for t in z], system.links()[0][1]
            assert form_67(z, count, parts) == (u + v) * (2 - k) * (2 - (2 + k) / (u * v))
    print('Theorems 2.1, 2.2(b), 6.1 and formulas (6.5), (6.7): 300 systems')


def linked_to_two():
    """Theorems 3.1 and 6.7 and formula (6.9)."""
    for _ in range(120):
        n = rng.choice((3, 4, 5))
        cycle = lambda x, y: (x[0] - y[0]) % n in (1, n - 1)
        system = random_system(rng, n, 3 if n < 5 else 2, cycle)
        assert second(system) <= 1
        z = random_free(rng, n)
        assert form_64(z, *system.counts(z)) >= 0
        e, u, rows = system.links(), [t + 2 for t in z], range(n)
        k = [e[r][(r + 1) % n] for r in rows]
        mu = signed(rows, e, u)
        a = [signed(without(rows, r), e, u) for r in rows]
        left = [signed([(r + j) % n for j in range(1, n - 1)], e, u) for r in rows]
        right = [signed([(r + j) % n for j in range(2, n)], e, u) for r in rows]
        if n == 3:  # two rows of a triangle are linked, a path of one row is not affected
            left, right = [u[(r + 1) % 3] for r in rows], [u[(r + 2) % 3] for r in rows]
        value = 4 * math.prod(k) * sum(1 / x for x in a)
        for r in rows:
            assert mu == u[r] * a[r] - k[r - 1] * left[r] - k[r] * right[r]
            value += (k[r - 1] * left[r] - k[r] * right[r]) ** 2 / a[r]
            value += 2 * a[r] * (2 - k[r - 1] - k[r])
        assert mu * form_64(z, mu, a) == value
    print('Theorems 3.1 and 6.7, formulas (6.8) and (6.9): 120 systems')


def one_row_for_each_label():
    """Lemma 4.2, Theorems 4.1 and 6.4 (without blocks)."""
    for _ in range(150):
        n = rng.choice((3, 4, 5))
        k = rng.choice((2, 3, 4)) if n < 5 else 2
        system = random_system(rng, n, k, one_partner_row(rng, n, k))
        count, parts = system.counts()
        e, rows = system.links(), range(n)
        assert count == signed(rows, e, [2] * n) >= 2
        assert parts == [signed(without(rows, r), e, [2] * n) for r in rows]
        assert second(system) <= 1 and sum(parts) >= n * n
        z = random_free(rng, n)
        assert form_64(z, *system.counts(z)) >= 0
        for r in rows:
            h, q = system.means(r, z)
            assert q - h * h <= h * (2 - h) / 2
    print('Lemma 4.2, Theorems 4.1 and 6.4: 150 systems')


def forests():
    """Theorems 2.2(a) and 5.3 and the remark on forests after Theorem 6.3."""
    for _ in range(120):
        n = rng.choice((3, 4, 5))
        parent = [None] + [rng.randrange(i) for i in range(1, n)]
        system = random_system(rng, n, 3 if n < 5 else 2, lambda x, y: parent[y[0]] == x[0])
        count, parts = system.counts()
        assert second(system) <= 1 and sum(count / c for c in parts) >= 2
        z = random_free(rng, n)
        assert form_64(z, *system.counts(z)) >= 0
    print('Theorems 2.2(a), 5.3 and forests in Section 6.2: 120 systems')


def link_masses():
    """Theorem 6.10, with the condition on the sums of max(e, sqrt e)."""
    found = several = 0
    while found < 200:
        n = rng.choice((3, 4, 5))
        k = 3 if n == 5 else rng.choice((3, 4))
        keep = {p: rng.random() < .5 for p in itertools.product(
            itertools.product(range(n), range(k)), repeat=2)}
        system = random_system(rng, n, k, lambda x, y: keep[x, y])
        if any(sum(max(float(x), math.sqrt(x)) for x in row) > 2 for row in system.links()):
            continue
        found += 1
        several += any(len({j for j, _ in p}) > 1 for row in system.partners for p in row)
        assert second(system) <= 1
        z = random_free(rng, n)
        assert form_64(z, *system.counts(z)) >= 0
    print('Theorem 6.10: 200 systems, %d of them with a label with partners in two rows' % several)


def path_identity():
    """Lemma 6.5, the path identity of Heilmann and Lieb."""
    for _ in range(150):
        n = rng.randint(2, 6)
        x = [Q(rng.randint(-3, 3)) for _ in range(n)]
        w = [[0] * n for _ in range(n)]
        for i, j in itertools.combinations(range(n), 2):
            if rng.random() < .7:
                w[i][j] = w[j][i] = Q(rng.randint(-3, 3))
        minus = [[-t for t in row] for row in w]
        f = lambda rows: signed(rows, minus, x)
        rows = list(range(n))
        value = f(rows[1:]) * f(without(rows, 1)) - f(rows) * f(rows[2:])
        for k in range(n - 1):
            for middle in itertools.permutations(rows[2:], k):
                path = [0, *middle, 1]
                value -= (math.prod(-w[a][b] for a, b in zip(path, path[1:]))
                          * f([r for r in rows if r not in path]) ** 2)
        assert value == 0
    print('Lemma 6.5: 150 graphs')


if __name__ == '__main__':
    for test in (figure_1, figure_2, examples, rings, lemma_34, all_systems, linked_to_two,
                 one_row_for_each_label, forests, link_masses, path_identity):
        test()
    print('all tests passed')
