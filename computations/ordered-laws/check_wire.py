"""Exact finite part of the mean-square wire example, standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

A, B, C, Z = (tuple(range(i, i + 4)) for i in (0, 4, 8, 12))
base = {(0, 4), (0, 8), (1, 4), (1, 8), (3, 7), (3, 10),
        (5, 9), (6, 9), (7, 10)}
fresh = (base - {(5, 9), (6, 9)}) | {(14, 9), (15, 9)}
wired = fresh | set(product(B[1:3], Z[:2]))


def check(ok):
    if not ok:
        raise ValueError("certificate failed")


def legal(edges, w):
    return not any(i in w and j in w for i, j in edges)


def shape(rows, edges):
    check(all(any(i in r and j not in r for r in rows) and
              any(j in r for r in rows) for i, j in edges))
    check(max(Counter(x for e in edges for x in e).values()) <= 2)


def law(rows, edges, words):
    # All listed words have equal mass, with repetitions counted.
    check(all(len(w) == len(rows) and all(x in r for x, r in zip(w, rows))
              and legal(edges, w) for w in words))
    check(len(words) > 0)
    for k, row in enumerate(rows):
        check(all(4 * sum(w[k] == x for w in words) == len(words) for x in row))
        prev = Counter(w[:k] for w in words)
        nxt = Counter(w[:k+1] for w in words)
        for h, n in prev.items():
            p = [Q(nxt[h + (x,)], n) for x in row]
            check(max(p) <= Q(1, 2) and 4 * sum(t*t for t in p) <= 2)


def main():
    shape((A, B, C), base)
    shape((A, B, Z, C), wired)
    shape((A, B, Z, C), fresh)
    # Verify a pointwise identity for every legal prefix. Under uniform
    # marginals its RHS averages to 1/2 + P(2,4). The events 3 and 7
    # are disjoint, so their two indicators add without double counting.
    for a, b in product(A, B):
        if not legal(base, (a, b)):
            continue
        free = [c for c in C if legal(base, (a, b, c))]
        check(11 in free and len(free) >= 2)
        check(int(len(free) == 2) ==
              int(a in (0, 1)) + int(b in (5, 6)) + int(a == 3)
              + int(b == 7) - 1 + int((a, b) == (2, 4)))
    check([a for a in A if legal(base, (a, 4))] == [2, 3])
    # On a two-point support 4 sum p^2 = 2 + 2(p1-p2)^2.
    # Uniform 11 therefore forces P(2,4)=0. Now 4 requires 3,
    # of the same mass, forcing conditional energy 4 > 2.
    for r, s in combinations((A, B, C), 2):
        pairs = [p for p in combinations(s, 2)]
        choices = next(t for t in product(pairs, repeat=4)
                       if all(legal(base, (i, j)) for i, p in zip(r, t) for j in p)
                       and all(sum(j in p for p in t) == 2 for j in s))
        law((r, s), base, [(i, j) for i, p in zip(r, choices) for j in p])
    words = []
    for a, pair in enumerate(((5, 7), (6, 7), (4, 6), (4, 5))):
        for z, b in product(Z[2:] if a in (2, 3) else Z[:2], pair):
            free = [c for c in C if legal(fresh, (a, b, z, c))]
            check(len(free) in (2, 3))
            words.extend((a, b, z, c) for c in free[:2])
    law((A, B, Z, C), fresh, words)
    print("Verified support identities, three deletion laws and 32-word fresh law.")


if __name__ == "__main__":
    main()
