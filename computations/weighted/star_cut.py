"""The numbers in Table 3 and in the proof of Corollary 10.2, in rational arithmetic."""
from fractions import Fraction as F


def exp_neg(x):
    """Rational bounds for exp(-x), 0 <= x <= 2, from partial sums of the alternating series."""
    term = total = F(1)
    for i in range(1, 32):
        term *= -x / i
        total += term
    return total, total + term * -x / 32      # an odd and an even partial sum


def constants(d):
    """p, m, s and bounds for beta and L."""
    k = 2 * d
    p, m = F(1, k), k - 1
    s = F(1, 2) - p
    low, high = exp_neg(1 / (2 * s))
    beta = s * (1 - high), s * (1 - low)
    return p, m, s, beta, tuple(b / (1 - b) for b in beta)


def least(test):
    """The least integer n >= 0 with test(n), for a monotone test."""
    high = 1
    while not test(high):
        high *= 2
    low = -1
    while high - low > 1:
        mid = (low + high) // 2
        low, high = (low, mid) if test(mid) else (mid, high)
    return high


def table(d):
    p, m, s, beta, bound_l = constants(d)
    e = 2 - p

    def b(c):
        return F(c, 2) - m * p**2 / s

    rows = []
    for x, l in zip(beta, bound_l):
        rows.append((
            least(lambda n: n > m - 2 * e + 2 * x * (b(m) - 2 * e)),
            least(lambda h: 2 * h * p**2 + e > l * b(m) / 2 + (1 - l) * m * p / 2),
            least(lambda t: t + e > l * b(m + t) / 2 + (1 - l) * m * p / 2),
        ))
    assert rows[0] == rows[1], "bounds for exp are too weak"
    return rows[0]


if __name__ == "__main__":
    for d, claim in ((44, (108, 31693, 10)), (48, (119, 41974, 11)), (100, (256, 422417, 24))):
        got = table(d)
        print(d, *got)
        assert got == claim
    p, m, s, beta, l = constants(44)
    assert beta[0] > F("0.313") and l[0] > F("0.4556") and m * p**2 / s < F("0.024")
    # the linear functions of d at 44, and their slopes
    assert 2 * 44 - 5 + F("0.626") * (44 - F("4.53")) > F("2.4") * 44 and 2 + F("0.626") > F("2.4")
    assert 2 * (F("0.2278") * (44 - F("0.53")) - 2) > F("0.35") * 44 and 2 * F("0.2278") > F("0.35")
    left = 1 - F("0.1139")
    assert F("0.2278") * (44 - F("0.53")) - 2 > F("0.2") * 44 * left and F("0.2278") > F("0.2") * left
    # the limits: s = 1/2, beta = (1 - 1/e)/2
    low, high = exp_neg(F(1))
    b0, b1 = (1 - high) / 2, (1 - low) / 2
    for x in (b0, b1):
        y = x / (1 - x)
        assert round(float(2 + 2 * x), 2) == 2.63 and round(float(y), 3) == 0.462
        assert round(float(y / 2 / (1 - y / 4)), 3) == 0.261
    print("Corollary 10.2 and the limits agree")
