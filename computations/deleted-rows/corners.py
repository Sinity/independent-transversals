"""Rational endpoint checks for Section 6.2. Run without -O."""
from fractions import Fraction as Q
from itertools import product
from math import prod

assert __debug__


def certify(values, strict):
    # Newton coefficients at the starting integer, lowest order first.
    first = values[0]
    assert not strict or first > 0
    while values:
        assert values[0] >= 0
        values = [y-x for x, y in zip(values, values[1:])]
    return first


def short(b):
    cut = Q(1) if b == 1 else Q(4, 5)
    for t, piece in product((0, 1), repeat=2):
        for e in ((Q(0), cut) if piece == 0 else (cut, Q(2))):
            values = []
            for c in range(8-b, 11-b):
                M = c-t
                if b == 1:
                    A = 1/(2+2*t+e)
                    D = 2*M-e
                    N = max(1, 2-e)*(M+e/2)
                else:
                    A = 1/(2*(2+2*t+e)) + Q(1, 4+2*t)
                    D = 2*M
                    N = (2-e)*(M+e/2)+e if piece == 0 else M+e/2+2
                assert min(D, N) > 0
                values.append((1-A)*D*N-(c-2)*N-2*D)
            if certify(values, b == 1 and e > 0) == 0:
                print("Zero at starting length (b, t, piece, e)", b, t, piece, e)


def longer():
    for g in (Q(0), Q(2, 3), Q(2)):
        for ds in ((2*(2+g), 8, max(6-g, 8-4*g)),
                   (8, 4*(2+g), 2*(4+g), max(6, 8-3*g))):
            assert sum(Q(1, d) for d in ds) <= Q(1, 2)
    for e, j in product((0, 2), range(3)):
        values = []
        for c in range(4, 9):
            counts = [1, 2, c-3]
            counts[j] -= 1
            den = [4*c-2*e, c+4-e//2, 2*c+4-e]
            den.append(den[j]-[4, 1, 2][j])
            assert min(den) > 0
            cost = sum(Q(k, z) for k, z in zip(counts+[1], den))
            values.append((Q(1, 2)+Q(e, 32)-cost)*prod(den))
        print("Cycle margin at four after clearing (e, class, margin)",
              e, j, certify(values, True))


if __name__ == "__main__":
    short(1)
    short(2)
    longer()
    print("ALL OK")
