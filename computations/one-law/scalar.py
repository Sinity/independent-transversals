"""Exact check of the one-variable inequalities in the proofs of Lemma 7.3 and Lemma 7.4 (G is called W, g is ga). Standard library, about a second.

W(t) = 1 + al t + be t^2,  ga = al+be,  w = 1+ga,  g(u) = W(2u)-1,  k(u) = u/(1-u),  c0 = 2 ga/w.
A polynomial is >= 0 on an interval if its Bernstein coefficients there are >= 0; otherwise the interval is halved.
"""
from fractions import Fraction as Q
from math import comb

al, be = Q(323, 1000), Q(64, 1000)
ga, w = al + be, 1 + al + be
c0 = 2 * ga / w


def add(*ps):
    n = max(map(len, ps))
    return [sum((p[i] for p in ps if i < len(p)), Q(0)) for i in range(n)]


def mul(p, q):
    r = [Q(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def sc(x, p):
    return [Q(x) * y for y in p]


def val(p, x):
    r = Q(0)
    for y in reversed(p):
        r = r * x + y
    return r


def bern(p, lo, hi):
    """Bernstein coefficients of p on [lo, hi]"""
    n, h = len(p) - 1, hi - lo
    s = [sum(p[j] * comb(j, i) * lo ** (j - i) for j in range(i, n + 1)) * h ** i for i in range(n + 1)]
    return [sum(s[i] * Q(comb(m, i), comb(n, i)) for i in range(m + 1)) for m in range(n + 1)]


def nonneg(p, lo, hi, depth=0):
    b = bern(p, lo, hi)
    if min(b) >= 0:
        return 1
    if b[0] < 0 or b[-1] < 0 or depth > 40:
        raise SystemExit(f'FAILS near {float(lo)}..{float(hi)}')
    m = (lo + hi) / 2
    return nonneg(p, lo, m, depth + 1) + nonneg(p, m, hi, depth + 1)


def check(name, p, lo, hi):
    k = nonneg(p, Q(lo), Q(hi))
    xs = [Q(lo) + (Q(hi) - Q(lo)) * i / 200 for i in range(201)]
    print(f'  ok  {name}: [{float(Q(lo))}, {float(Q(hi))}], {k} intervals, least value on a grid {float(min(val(p, x) for x in xs)):.2e}')


one, u = [Q(1)], [Q(0), Q(1)]
s = add(one, sc(-1, u))                                   # 1-u
g = [Q(0), 2 * al, 4 * be]
G = lambda x: [Q(x)]

print('the weight')
lo, hi = Q(6931471, 10**7), Q(6931472, 10**7)             # bounds for ln 2 from the series of artanh(1/3)
part = 2 * sum(Q(1, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(12))
assert lo < part and part + Q(1, 3 ** 24) < hi
assert 2 * be - al * al - al * be - be * be / 4 > 0       # W(s)W(t) <= W(s+t) for s+t <= 1
assert be <= 1 - hi - hi * hi / 2 and ga >= 2 * hi - 1    # W >= Lambda
assert w * w < 2                                          # W(1)/2 < 2^(-1/2)
print(f'  ok  W(1) = {float(w)}, W(1)/2 = {float(w/2)}, its square {float(w*w/4)}, c0 = {float(c0)}')

print('visible parent')
d1 = al + 2 * be
assert 8 * be - 2 * d1 + 6 * be < 0 and 6 * be < 2 * d1   # F'' < 0 for D >= 1, a <= 2, q <= 1
assert 2 * al - 4 * be > 0                                # -F'(1) increases in a <= 2 for D >= 1
check("2D - D^2 - (4 al D - (1-al) D^2 - 4 be)", [4 * be, 2 - 4 * al, -al], 1, 2)
check('u <= 9/20: (2-w)(1-u)(4 al + 8 be u) - u', add(sc(2 - w, mul(s, [4 * al, 8 * be])), sc(-1, u)), 0, Q(9, 20))
check('u >= 9/20: 2 ga (2u-2+w) - (2-w)^2 (1-u)', add(sc(2 * ga, [w - 2, Q(2)]), sc(-(2 - w) ** 2, s)), Q(9, 20), Q(1, 2))
check('2 W(2u) (1-u) - w', add(sc(2, mul(add(one, g), s)), G(-w)), 0, Q(1, 2))

print('hidden parent, bound (B1)')
u1, c1 = Q(43, 200), Q(23, 50)
br = add(G(Q(1, 2) - ga), sc(-1, u), sc(Q(-1, 2), g))     # 1/2 - ga - u - g/2
SA = lambda c: add(mul(add(G(c / 2 - ga * c), sc(1 - c / 2, g)), s), sc(-ga, u))                      # times (1-u)
SB0 = lambda c: add(g, sc(c, br))
SB1 = lambda c: add(mul(add(g, sc(c, br)), mul(s, s)), sc(-ga, mul(u, s)), sc(Q(1, 2), mul(u, [Q(1), Q(-4), Q(4)])))  # times (1-u)^2
for c, n in ((Q(0), '0'), (c0, 'c0')):
    check(f'no cut, c = {n}', SA(c), 0, Q(1, 4))
    check(f'cut, h = 0, c = {n}', SB0(c), 0, Q(1, 4))
check('cut, h = 2k, c = 0', SB1(Q(0)), 0, Q(1, 4))
check('cut, h = 2k, c = c0', SB1(c0), 0, u1)
check('cut, h = 2k, c = 0.46', SB1(c1), u1, Q(1, 4))

print('hidden parent, bound (B2)')
gk = add(mul(g, s), sc(-ga, u))                           # (g - ga k)(1-u)
vx = add(mul(add(sc(Q(1, 2), g), G(ga)), s), sc(Q(-1, 2), u))   # vertex (g/2 + ga - k/2)(1-u)
check('vertex below 0.46', add(sc(c1, s), sc(-1, vx)), u1, Q(1, 4))
check('value at c = 0.46', add(gk, sc(-c1, vx), sc(c1 * c1 / 2, s)), u1, Q(1, 4))
check('c0 + k <= 1', add(sc(1 - c0, s), sc(-1, u)), u1, Q(1, 4))
u2 = Q(47, 100)
check('value at the vertex', add(sc(2, mul(gk, s)), sc(-1, mul(vx, vx))), Q(1, 4), u2)
check('vertex above 1-k', add(vx, sc(-1, add(s, sc(-1, u)))), u2, Q(1, 2))
check('value at c = 1-k', add(mul(add(g, G(-ga)), s), sc(Q(1, 2), mul(add(s, sc(-1, u)), add(one, sc(-1, g))))), Q(1, 4), Q(1, 2))
print('ALL CHECKS PASSED')
