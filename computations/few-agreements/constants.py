"""Exact checks of the numbers in 'Independent transversals with few agreements'.

Standard library only, rational numbers throughout. Every logarithm is enclosed between two
rationals, and no floating point enters a comparison. The local inequalities of the paper are
inputs; this program checks the integrals.

    python3 -IB constants.py

1. The constant C of (26) is below 4.70924, hence below 4.71.
2. The function g of (7) is at least the function of the earlier paper 'Minimizing agreements
   between independent transversals', on every piece.
3. The lower bounds b(d) of Table 1 for single degrees.
4. For every degree from 3 to 1700 the bound b(d) of Theorem 4 is above d/4.71 and above
   (2d)^((d-1)/(2d-1)).
Copyright 2026 Sinity, Apache-2.0.
"""
from fractions import Fraction as Q
from functools import lru_cache

# Right ends of the pieces in units of 1/10000 and their levels in units of 1/100000. The first
# piece starts at 299/5000. From 14/5 on the level is 2(1+t)/(1+3t).
LEVELS = [
    (1900, 100000), (2700, 99990), (2900, 99990), (3100, 99980), (3300, 99530), (3500, 99060),
    (3700, 98610), (3900, 98180), (4100, 97760), (4300, 97370), (4600, 96810), (4900, 96280),
    (5200, 95790), (5600, 95200), (6000, 94650), (6500, 94040), (7000, 93510), (7500, 93050),
    (8000, 92650), (8500, 92230), (9000, 91770), (9500, 91340), (10000, 90930), (10500, 90540),
    (11000, 90170), (11500, 89810), (12000, 89470), (12500, 89140), (13000, 88810), (13500, 88490),
    (14000, 88170), (14500, 87870), (15000, 87570), (16000, 86990), (17000, 86440), (18000, 85900),
    (19000, 85370), (20000, 84840), (22000, 83710), (24000, 82720), (26000, 81810), (28000, 80840),
]
GRID = [(Q(a, 10000), Q(b, 100000)) for a, b in LEVELS]
EARLY, LAST = Q(299, 5000), Q(14, 5)
assert len(GRID) == 42 and GRID[-1][0] == LAST
assert all(x[0] < y[0] for x, y in zip([(EARLY, 0)] + GRID, GRID))


def near(x):
    """log x = 2 atanh((x-1)/(x+1)) for 1 <= x <= 2, with a geometric tail."""
    t = (x - 1) / (x + 1)
    y = sum(2 * t**k / k for k in range(1, 32, 2))
    return y, y + 2 * t**33 / (33 * (1 - t * t))


TWO = near(Q(2))
SCALE = 10**15


@lru_cache(None)
def enclose(x):
    x, k = Q(x), 0
    assert x > 0
    while x < 1:
        x, k = 2 * x, k - 1
    while x > 2:
        x, k = x / 2, k + 1
    x_lo = Q((x * SCALE).__floor__(), SCALE)          # shorter fractions, still rigorous
    x_hi = min(Q(2), x_lo + Q(1, SCALE))
    a, b = near(x_lo)[0], near(x_hi)[1]
    a += min(k * TWO[0], k * TWO[1])
    b += max(k * TWO[0], k * TWO[1])
    return Q((a * SCALE).__floor__(), SCALE), -Q((-b * SCALE).__floor__(), SCALE)


def lo(x):
    return enclose(Q(x))[0]


def hi(x):
    return enclose(Q(x))[1]


def piece(c, u, v, a, b=None):
    """Lower bound for the integral of c/(u+vt) dt/t from a to b, for c, u, v, a > 0."""
    ratio = 1 + Q(u) / (Q(v) * a)
    if b is not None:
        ratio /= 1 + Q(u) / (Q(v) * b)
    return Q(c) / u * lo(ratio)


@lru_cache(None)
def tail(a):
    """Lower bound for the integral of g(t) dt/t from a on, for g in (B) and (C)."""
    a, total = Q(a), Q(0)
    if a < EARLY:
        total += piece(4, 5, 10, a, EARLY)
        a = EARLY
    for end, l in GRID:
        if a < end:
            total += piece(l / 2, 1, 1, a, end) + piece(1 - l / 2, 2, 1, a, end)
            a = end
    return total + piece(Q(3, 5), 1, 3, a) + piece(Q(4, 5), 2, 1, a)


# ---- 1. The constant
Z = Q(2199223, 33500)
a0 = 1 / (4 * Z - 10)
log_C = 18 * hi(Q(101, 100)) + hi(Z + 1 / a0) - tail(a0)
assert log_C < lo(Q(471, 100))
assert log_C < lo(Q('4.70924'))
print('C < 4.70924 < 4.71')

# ---- 2. The earlier levels: 6/7 up to 2/7, 4/5 up to 1, then 2(1+t)/(2+3t), all decreasing
def earlier(t):
    return Q(6, 7) if t <= Q(2, 7) else Q(4, 5) if t <= 1 else 2 * (1 + t) / (2 + 3 * t)


left = EARLY
for end, l in GRID:
    assert l > earlier(left)
    left = end
# From 14/5 on both are explicit. Below 299/5000 compare 4/(5+10t) with the earlier profile
# 4/(7(2+t))+3/(7(1+t)): the difference times 7(1+t)(2+t)(5+10t) is 6-51t-42t^2.
for t in (Q(0), Q(1), Q(2)):
    d1 = Q(4) / (5 + 10 * t) - Q(4, 7) / (2 + t) - Q(3, 7) / (1 + t)
    assert d1 * 7 * (1 + t) * (2 + t) * (5 + 10 * t) == 6 - 51 * t - 42 * t * t
assert 6 - 51 * EARLY - 42 * EARLY**2 > 0
print('the profile is above the earlier one everywhere')

# ---- 3 and 4. Single degrees
CK = [Q(1), Q(3), Q(6), Q(37, 3)]


@lru_cache(None)
def crossings(d):
    """The places theta >= 1 where the largest term of (2) can change."""
    K = [(k + 2) * d - (k + 1) for k in range(4)]
    cuts = {Q(1)}
    for i in range(4):
        for j in range(i):
            den = (i + 1) * CK[j] - (j + 1) * CK[i]
            if den:
                x = ((j + 1) * K[i] - (i + 1) * K[j]) / den
                if x > 1:
                    cuts.add(x)
    return K, sorted(cuts)


def agreement(d, start=Q(1), top=None):
    """Lower bound for the integral of B_d(theta) dtheta/theta from start to top."""
    K, cuts = crossings(d)
    cuts = [start] + [c for c in cuts if c > start and (top is None or c < top)]
    total = Q(0)
    for a, b in zip(cuts, cuts[1:] + [top]):
        mid = (a + b) / 2 if b else 2 * a
        k = max(range(4), key=lambda k: (k + 1) / (CK[k] * mid + K[k]))
        total += piece((k + 1) * (d - 1), K[k], CK[k], a, b)
    return total


def base_log(d, a=None, b=None):
    """Lower bound for the logarithm of the base in Theorem 4.

    The agreement bound is used for t < a and for 299/5000 < t < b, the profile g elsewhere. Any
    choice of a <= 299/5000 <= b is allowed; a = 299/5000 uses g only from b on, and b = None
    uses the agreement bound for all t."""
    if b is None:
        return agreement(d)
    a, b = Q(a), Q(b)
    assert 0 < a <= EARLY <= b
    ta, te, tb = 1 + d * a, 1 + d * EARLY, 1 + d * b
    total = agreement(d, Q(1), ta) + agreement(d, te, tb) + tail(b)
    # log(dT) - log(ta) - log(e/a) - log(tb/te) - log(T/b)
    total += lo(d * b * a * te / (ta * tb * EARLY))
    if a < EARLY:
        total += piece(4, 5, 10, a, EARLY)
    return total


def switches(d):
    """Rational switching points close to the best ones. Floating point is used for this choice
    only. Whatever is returned gives a valid bound."""
    def better(t):                                  # is the agreement bound above g at t?
        th = 1 + d * t
        bd = max((k + 1) * (d - 1) / ((k + 2) * d - (k + 1) + float(CK[k]) * th) for k in range(4))
        if t < EARLY:
            g = 4 / (5 + 10 * t)
        else:
            l = next((float(l) for e, l in GRID if t < e), 2 * (1 + t) / (1 + 3 * t))
            g = l / 2 / (1 + t) + (1 - l / 2) / (2 + t)
        return (1 + d * t * bd) / th > g
    e, x = float(EARLY), [Q(i, 2000) for i in range(1, 3000)]
    low = [t for t in x if t < EARLY]
    a = EARLY if better(e - 1e-9) else next((t for t in low if not better(float(t))), EARLY)
    b = next((t for t in x if t > EARLY and not better(float(t))), None)
    if not better(e + 1e-9):
        b = EARLY
    return a, b


from math import exp

table = {2: '1.605', 3: '2.120', 4: '2.625', 5: '3.122', 10: '5.449', 20: '9.611', 50: '20.50',
         100: '36.37', 200: '64.22', 500: '135.4', 1000: '237.3'}
for d, base in table.items():
    a, b = switches(d) if d > 3 else (None, None)
    value = base_log(d, a, b)
    print('d =', d, ' base >', base, '  computed', round(exp(value), 5), '  switches', a, b)
    assert value > hi(Q(base))

LAST_DEGREE = 1700
for d in range(3, LAST_DEGREE + 1):
    a, b = switches(d) if d > 3 else (None, None)
    value = base_log(d, a, b)
    assert value > hi(Q(d) / Q(471, 100))
    assert value > Q(d - 1, 2 * d - 1) * hi(Q(2 * d))
print('the bound for single degrees is the largest one for 3 <= d <=', LAST_DEGREE)
