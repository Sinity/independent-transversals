"""Independent check of formula (3.1) and Lemma 2.1. For each term without conflicts of cost at most n,
given by the numbers of positions in its unmarked rows and the number q of marked rows, compute 2^(L-1) times
its mean on a ring of L rows with n - L free rows, by a transfer matrix over all placements. Compare the least
values with R n L q as defined in Marks/Formula.lean. Standard library only."""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, perm

@lru_cache(maxsize=None)
def no_conflict(c):
    """Probability that c[i] draws in row i of a ring have no conflict. Trace over the events
    'no first half drawn in row i' (state 1) and its complement (state 0)."""
    def step(prev, state, k):
        z, e = F(1, 2 ** k), int(k == 0)
        if state:                       # no first half; also no second half if the previous row has a first one
            return z if prev else F(e)
        return 1 - z if prev else z - e
    total = 0
    for start in (0, 1):
        v = {start: F(1)}
        for k in c:
            v = {s: sum(v[p] * step(p, s, k) for p in v) for s in (0, 1)}
        total += v[start]
    return total

def partitions(total, largest, parts):
    yield ()
    if parts:
        for a in range(1, min(total, largest) + 1):
            for rest in partitions(total - a, a, parts - 1):
                yield (a,) + rest

def R(n, L, q):
    m = max(n - 2 * q, 0)
    return sum(F(2 ** j * L * comb(L + j, 2 * j), L + j) * perm(q, j) * perm(m, L - j) for j in range(L + 1)) / perm(n, L)

number = 0
for n, L in [(n, L) for n in range(2, 8) for L in range(2, n + 1)] + [(8, 4)]:
    for q in range(n // 2 + 1):
        values = {}
        for plain in partitions(n - 2 * q, n, n - q):
            rows = list(plain) + [0] * (n - q - len(plain)) + [None] * q
            total = count = 0
            for p, c in Counter(permutations(rows, L)).items():
                count += c
                if None not in p:
                    total += c * no_conflict(p)
            values[plain] = 2 ** (L - 1) * total / count
            number += 1
        assert min(values.values()) == R(n, L, q) == values[(1,) * (n - 2 * q)], (n, L, q)
assert [R(8, 4, q) for q in range(5)] == [1, F(19, 14), F(73, 70), F(18, 35), F(4, 35)]
table = {4: 1, 7: 2, 8: 3, 11: 4, 13: 5, 20: 8, 40: 16, 100: 44}
for n, needed in table.items():
    assert needed == max(next(q for q in range(n // 2 + 1) if R(n, L, q) < 1) for L in range(2, n + 1))
print(number, "values, formula (3.1) and the table agree")
