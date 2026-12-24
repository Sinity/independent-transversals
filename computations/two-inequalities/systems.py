"""Systems of rows, by listing all choices. The words and letters are those of the paper.

A system is a list of rows; a row is a list of masses with sum 2. Conflicts are a dictionary
{((i, a), (j, b)): c}, label a of row i against label b of row j, i < j, with a strength c between
0 and 1. The paper has c = 1; with a strength c the product of the masses gets a factor 1 - c.
With masses given as fractions all results are exact.
"""
import random
from fractions import Fraction as Q


class System:
    def __init__(self, rows, conflicts):
        self.rows = [list(row) for row in rows]
        self.partners = [[{} for _ in row] for row in rows]
        for ((i, a), (j, b)), c in conflicts.items():
            assert i != j and 0 <= c <= 1 and (j, b) not in self.partners[i][a]
            self.partners[i][a][j, b] = c
            self.partners[j][b][i, a] = c

    def check(self, slack=0):
        """Every row has mass 2 and every load is at most 1."""
        for row, partners in zip(self.rows, self.partners):
            assert min(row) >= 0 and abs(sum(row) - 2) <= slack
            for load in partners:
                assert sum(c * self.rows[j][b] for (j, b), c in load.items()) <= 1 + slack
        return self

    def links(self):
        """The link masses e[i][j]."""
        n = len(self.rows)
        e = [[0] * n for _ in range(n)]
        for i, row in enumerate(self.rows):
            for a, m in enumerate(row):
                for (j, b), c in self.partners[i][a].items():
                    e[i][j] += m * c * self.rows[j][b]
        return e

    def choices(self, z, skip=None):
        """All (weight, free) with weight > 0, for the rows other than skip. free[i][a] is the
        product of the factors 1 - c for label a of row i. The free labels have the masses z."""
        n = len(self.rows)
        free = [[1] * len(row) for row in self.rows]

        def go(i, weight):
            if i == n:
                yield weight, free
                return
            if i == skip:
                yield from go(i + 1, weight)
                return
            if z[i]:
                yield from go(i + 1, weight * z[i])
            for a, m in enumerate(self.rows[i]):
                w = weight * m * free[i][a]
                if not w:
                    continue
                old = [(j, b, free[j][b]) for j, b in self.partners[i][a]]
                for (j, b), c in self.partners[i][a].items():
                    free[j][b] = free[j][b] * (1 - c)
                yield from go(i + 1, w)
                for j, b, f in old:
                    free[j][b] = f

        yield from go(0, 1)

    def counts(self, z=None):
        """Z and the list of all Z_r."""
        z = z or [0] * len(self.rows)
        return (sum(w for w, _ in self.choices(z)),
                [sum(w for w, _ in self.choices(z, r)) for r in range(len(self.rows))])

    def means(self, r, z):
        """h_r and q_r, the means of F_r and of its square."""
        total = first = second = 0
        for w, free in self.choices(z, r):
            f = sum(m * x for m, x in zip(self.rows[r], free[r]))
            total, first, second = total + w, first + w * f, second + w * f * f
        return first / total, second / total


def ring(n):
    """Two labels of mass 1 in every row; the second is in conflict with the first of the next."""
    return System([[Q(1), Q(1)]] * n,
                  {tuple(sorted([(i, 1), ((i + 1) % n, 0)])): 1 for i in range(n)})


def form_64(z, count, parts):
    """The left side of (6.4)."""
    return sum(count / c - (t * t + 4 * t) * c / count for t, c in zip(z, parts))


def form_67(z, count, parts):
    """The left side of (6.7)."""
    return sum((count ** 2 - (t * t + 4 * t) * c * c - 4) / c for t, c in zip(z, parts))


def random_masses(rng, k):
    x = [rng.randint(1, 12) for _ in range(k)]
    return [Q(2 * t, sum(x)) for t in x]


def random_system(rng, n, k, allowed=lambda x, y: True, strengths=False):
    """n rows with k labels. Goes through the allowed pairs in random order and adds a conflict
    whenever the loads stay at most 1."""
    rows = [random_masses(rng, k) if rng.random() < .7 else [Q(2, k)] * k for _ in range(n)]
    pairs = [((i, a), (j, b)) for i in range(n) for j in range(i + 1, n)
             for a in range(k) for b in range(k) if allowed((i, a), (j, b))]
    rng.shuffle(pairs)
    load, conflicts = {}, {}
    for x, y in pairs[:rng.randint(len(pairs) // 2, len(pairs))]:
        mx, my = rows[x[0]][x[1]], rows[y[0]][y[1]]
        room = min(1, (1 - load.get(x, 0)) / my, (1 - load.get(y, 0)) / mx)
        c = room if room == 1 or strengths else 0
        if strengths and rng.random() < .5:
            c *= Q(rng.randint(0, 8), 8)
        if c:
            conflicts[x, y] = c
            load[x] = load.get(x, 0) + c * my
            load[y] = load.get(y, 0) + c * mx
    return System(rows, conflicts).check()


def random_free(rng, n):
    """Masses of free labels between 0.001 and about 4, equal in some cases."""
    z = [Q(max(1, round(1000 * 10 ** rng.uniform(-3, .6))), 1000) for _ in range(n)]
    return [z[0]] * n if rng.random() < .25 else z


def one_partner_row(rng, n, k):
    """A rule for random_system: every label has all its partners in one other row."""
    row = {(i, a): rng.choice([j for j in range(n) if j != i]) for i in range(n) for a in range(k)}
    return lambda x, y: row[x] == y[0] and row[y] == x[0]
