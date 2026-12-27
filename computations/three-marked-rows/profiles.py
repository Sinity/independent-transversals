"""Conflict-free patterns on a four-ring with four free rows, compared with eight free rows.

A pattern has some rows with labels that carry factors s and other rows with labels that carry none.
Labels plus factors are at most eight. Every row of the ring has two halves; the first half of row i
is in conflict with the second half of row i+1. A factor s is 0 on the ring and 1 on a free row.
The program finds 8 * (mean on the ring host) for every pattern without conflicts, by going through
all injections of the rows of the pattern and all choices of halves. Standard library only.
"""
from fractions import Fraction
from itertools import permutations, product
from math import comb, perm

def profiles():
    """(plain, marked): numbers of labels in the rows without factors; one factor per marked row."""
    def parts(total, largest):
        yield ()
        for a in range(1, min(total, largest) + 1):
            for rest in parts(total - a, a):
                yield (a,) + rest
    for q in range(5):
        for plain in parts(8 - 2 * q, 8):
            if q + len(plain) <= 8:
                yield plain, q

def value(plain, q):
    """Extra labels or factors in a marked row change nothing: it has to be a free row."""
    total = count = 0
    for image in permutations(range(8), len(plain) + q):
        count += 1
        if any(row < 4 for row in image[len(plain):]):
            continue
        labels = {row: k for row, k in zip(image, plain) if row < 4}
        rows = sorted(labels)
        for halves in product(*[range(2 ** labels[r]) for r in rows]):
            seen = {r: {h >> i & 1 for i in range(labels[r])} for r, h in zip(rows, halves)}
            if not any(0 in seen[r] and 1 in seen.get((r + 1) % 4, ()) for r in rows):
                total += Fraction(1, 2 ** sum(labels.values()))
    return 8 * total / count

def formula(n, ring, q):
    """R_q(n, ring), formula (3.1)."""
    m = n - 2 * q
    total = sum(Fraction(2 ** j * ring * comb(ring + j, 2 * j), ring + j) * perm(q, j) * perm(m, ring - j)
                for j in range(ring + 1))
    return total / perm(n, ring)

def needed(n):
    """The largest number of marked rows that Theorem 3.1 gives, over all rings."""
    return max(next(q for q in range(n // 2 + 1) if formula(n, ring, q) < 1) for ring in range(2, n + 1))

if __name__ == "__main__":
    best, number = {}, 0
    for plain, q in profiles():
        v = value(plain, q); number += 1
        if q not in best or v < best[q][0]:
            best[q] = v, plain
    print(number, "patterns without conflicts")
    for q, (v, plain) in sorted(best.items()):
        assert v == formula(8, 4, q) and plain == (1,) * (8 - 2 * q)
        print("factors in", q, "rows: smallest value", v)
    print("marked rows needed:", {n: needed(n) for n in (4, 7, 8, 11, 13, 20, 40, 100)})
