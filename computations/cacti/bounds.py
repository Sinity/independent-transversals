"""The finite part of the proof of Theorem 1.1 (b < 128), the numbers for b >= 128,
and the triangle in Section 2, in rational arithmetic."""
from fractions import Fraction as F
from functools import cache
from itertools import product


@cache
def cycle(a):
    # (4.4) with a = A
    if a <= 0:
        return F(1)
    # Bound log(1+a/2) by unit trapezoids for 1/t on [2,2+a].
    integral = sum(F(1, i) + F(1, i + 1) for i in range(2, 2+a)) / 2
    return F(3, a+2) + 2 * integral / a


def off(b, leaves, triangle):
    # the b largest values 1/M_s allowed by the multiplicities, see (4.1)
    growth = F(3, 4) if triangle else 1
    minimum = F(2) ** (leaves - 3)
    slots = []
    for s in range(1, b+1):
        children = 1 if s == 1 else max(2, s-1)
        core = 2 + growth * (b-s)
        slots.append((max(minimum, children * core), min(leaves, b//s)))
    left = b
    total = F()
    for denominator, avail in sorted(slots):
        use = min(left, avail)
        total += F(use, denominator)
        left -= use
        if not left:
            break
    assert left == 0
    return total


def cost(b, leaves, triangle):
    # rows on the cycle: the smaller of (4.2) and 3/(b+2) or (4.4)
    base = F(3, b+2) if triangle else cycle(b-leaves)
    return min(base, F(6*(leaves+1), 2**leaves)) + off(b, leaves, triangle)


def certificate():
    for tri, start in ((True, 18), (False, 25)):
        table = [(cost(b, l, tri), b, l) for b in range(1, 128)
                 for l in range(1, b+1)]
        assert len(table) == 8128
        selected = [(v, b, l) for v, b, l in table if b >= start or l >= 8]
        top = max(selected)
        assert top[0] < 1
        previous = max(row for row in table if row[1] == start-1)
        assert previous[0] > 1   # limitation of the bound, not a counterexample
        print("triangle", tri, "tested", len(table), "claimed", len(selected),
              "worst claimed", top, "preceding cutoff", previous)

    # Rational checks for the infinite tail of the argument. log(2)<.694
    # follows by truncating the positive series for exp(.694) at degree 4.
    v = F(347, 500)
    assert 1 + v + v**2/2 + v**3/6 + v**4/24 > 2
    assert F(4, 3*128) * (11*(2+7*v) + 3+7*v) < F(87, 100)
    assert cycle(117) < F(1, 10)


def boundary():
    # An unweighted d=2 triangle with a pin having only 3/4 extensions.
    # Row P has two twins of each kind. The other rows have one blocked
    # vertex and three vertices inducing K3,3 minus a perfect matching.
    def forbidden(p, a, b):
        return (int(p < 2 and a == 0) + int(p < 2 and b == 0)
                + int(a > 0 and b > 0 and a != b))

    triples = list(product(range(4), repeat=3))
    # Each conflict spans two rows, so summing over triples counts it four times.
    link_total = F(sum(forbidden(*t) for t in triples), 4*4)
    for i in range(3):
        for v in range(4):
            adjacent = sum(forbidden(*t) for t in triples if t[i] == v)
            # Subtract edges not incident to this row, then divide out the free row.
            opposite = (6, 2, 2)[i]
            assert (adjacent-opposite) <= 2*4
    pin = F(sum(forbidden(0, a, b) == 0 for a, b in product(range(4), repeat=2)), 4)
    z = F(sum(forbidden(*t) == 0 for t in triples), 8)
    assert (pin, z, link_total) == (F(3, 4), F(13, 4), F(5, 2))
    assert z < 6-link_total
    print("triangle pin", pin, "full count", z, "forest expression", 6-link_total)


if __name__ == "__main__":
    assert __debug__
    certificate()
    boundary()
