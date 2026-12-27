"""Exact bounds used in 'Minimizing agreements between independent transversals'.

Run with Python 3, no dependencies. The score parameters and the local
inequalities are inputs from More independent transversals. This checks
the new integrals, not the combinatorics. Copyright 2026 Sinity, Apache-2.0.
"""
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ArithmeticError("failed rational comparison")


def log_unit(x):
    """Bounds for log(x) for 1 <= x <= 2 by a geometric tail."""
    check(1 <= x <= 2)
    u = (x - 1) / (x + 1)
    n = 35
    lower = sum(2 * u**j / j for j in range(1, n, 2))
    return lower, lower + 2 * u**n / (n * (1 - u**2))


two_lo, two_hi = log_unit(Q(2))


def log_lo(x):
    x = Q(x)
    check(x > 0)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2)**k:
        k -= 1
    return log_unit(x / Q(2)**k)[0] + k * (two_lo if k >= 0 else two_hi)


def integral(a, b, u, v=1):
    """Lower bound for the integral of 1/(u + vt) against dt/t."""
    check(a > 0 and u > 0 and v > 0 and (b is None or a <= b))
    ratio = 1 + Q(u) / (v * a)
    if b is not None:
        ratio /= 1 + Q(u) / (v * b)
    return log_lo(ratio) / u


def tail(t):
    """Lower bound for the two-helper integral from t to infinity."""
    check(t > 0)
    total = Q(0)
    for end, s in [(Q(2, 7), Q(1, 2)), (Q(1), Q(1, 3))]:
        if t < end:
            total += (2 * integral(t, end, 2)
                      + (1 + s) * integral(t, end, 1)) / (3 + s)
            t = end
    return total + Q(3, 4) * (integral(t, None, 2) + integral(t, None, 2, 3))


def count():
    start, cut = Q(1, 595), Q(1, 13)
    z = Q(39340659122, 259133125)
    score_log = Q("0.0986") * (log_lo(Q("0.768")) + 20 * log_lo(1 / Q("1.108")))
    gain = 4 * integral(start, cut, 5, Q(37, 3)) + tail(cut)
    log_ratio = log_lo(Q("6.455") * start / (1 + z * start)) + score_log + gain
    check(log_ratio > Q(9, 100000))
    print("C < 6.455, verified log margin > 0.00009")


def finite(d, cut):
    """A fixed switch at theta = 1+d*cut. Use the old bounds up to there."""
    top = 1 + d * cut
    value = log_lo(d * cut / top) + tail(cut)
    cuts = [Q(1), Q(d, 13), Q(d, 3), Q(d), top]
    for k in range(4):
        left = max(1, cuts[3 - k])
        right = min(top, cuts[4 - k])
        if left < right:
            u = (k + 2) * d - (k + 1)
            v = [1, 3, 6, Q(37, 3)][k]
            value += (k + 1) * (d - 1) * integral(left, right, u, v)
    return value


count()
for degree, switch, base in [(4, "1", "2.602"), (5, ".694", "3.082"),
                             (10, ".395", "5.292"), (20, ".223", "9.211"),
                             (50, ".155", "19.42"), (100, ".124", "34.14"),
                             (1000, ".082", "218.85"), (5000, ".077", "794.93")]:
    check(finite(degree, Q(switch)) + log_lo(1 / Q(base)) > 0)
    print(f"d = {degree}, base > {base}")

# Universal energy estimate from the score argument alone.
a = Q(1, 375)
z = Q(39340659122, 259133125)
gain = Q("0.0986") * (log_lo(Q("0.768")) + 20 * log_lo(1 / Q("1.108")))
check(log_lo(8 * a / (1 + z * a)) + gain + tail(a) > 0)
print("Energy coefficient < 8")
