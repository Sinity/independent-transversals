"""Two disjoint conflicts and two marked labels: the finite sums in the proof of Theorem 11.4.

A half-row matching has eight rows with two halves of weight 1/2, and some pairs of halves are adjacent.
T(q, e) is a term with 8 - q labels in different rows: q of them have a factor and no neighbour, and the others have
exactly e disjoint adjacencies. value() finds its mean from the definition, over all choices of the rows and halves.
Standard library only, a few seconds. Ends with ALL OK.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial

def matchings(k, e):
    return factorial(k) // (2 ** e * factorial(e) * factorial(k - 2 * e))

def value(system, q, e, n=8):
    """system: list of pairs of halves (row, side), each half at most once."""
    partner = {}
    for a, b in system:
        assert a not in partner and b not in partner and a[0] != b[0]
        partner[a], partner[b] = b, a
    total = count = 0
    for marked in combinations(range(n), q):
        rest = [r for r in range(n) if r not in marked]
        for unused in combinations(rest, q):
            count += 1
            plain = [r for r in rest if r not in unused]
            used = sorted(marked + tuple(plain))
            for sides in product((0, 1), repeat=len(used)):
                chosen = dict(zip(used, sides))
                if any((r, chosen[r]) in partner for r in marked):
                    continue                             # the factor 1 - 2 m is 0
                hits = {r for r in plain if (r, chosen[r]) in partner
                        and chosen.get(partner[r, chosen[r]][0]) == partner[r, chosen[r]][1]}
                total += len(hits) == 2 * e
    return Q(total, count * 2 ** (n - q) * matchings(n - 2 * q, e))

def ring(k):
    return [((i, 1), ((i + 1) % k, 0)) for i in range(k)]

def F(system, n=8):
    return sum(all(not (s[a[0]] == a[1] and s[b[0]] == b[1]) for a, b in system) for s in product((0, 1), repeat=n))

def odd(k):
    return 1 if k <= 0 else k * odd(k - 2)

def main():
    pairs = [((2 * i, 1), (2 * i + 1, 0)) for i in range(4)]
    switches = [[pairs[i] for i in range(4) if m >> i & 1] for m in range(16)]
    sign = [(-1) ** len(s) for s in switches]
    weight = lambda f: f([]) + 280 * f(ring(8)) - 560 * sum(c * f(s) for c, s in zip(sign, switches))
    assert weight(lambda s: F(s) - 2) == -306 and F(ring(8)) == 2 and F(ring(7)) == 4
    table = {}
    for q in range(5):
        for e in range(5 - q):
            table[q, e] = weight(lambda s: value(s, q, e))
            d = sum(c * value(s, q, e) for c, s in zip(sign, switches))
            assert d == Q((-1) ** e * 2 ** q * factorial(q) * odd(7 - 2 * q - 2 * e), 105 * 256)
        print("factors", q, " by adjacencies:", *(table[q, e] for e in range(5 - q)))
    assert {k: v for k, v in table.items() if v < 0} == {(1, 2): Q(-1, 24), (2, 2): Q(-1, 6), (4, 0): -7}
    assert value(ring(7), 1, 2) == Q(7, 7680)
    assert 306 * 24 == 7344 and 2 / Q(7, 7680) == Q(15360, 7) and (7344 - Q(15360, 7)) / 4 == Q(9012, 7)
    print("ALL OK")

if __name__ == "__main__":
    main()
