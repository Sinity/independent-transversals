"""Exact bounds on a polygon in the y-plane, for the two tails in the paper.

Every number is an integer multiple of 1/S and is rounded in the safe
direction, or it is a fraction. Floating point is used for printing only.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

S = 10**12


def need(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def dn(x):
    return Q(x.numerator * S // x.denominator, S)


def up(x):
    return -dn(-x)


def rdn(x):
    return Q(isqrt(x.numerator * S * S // x.denominator), S)


def rup(x):
    return rdn(x) + Q(1, S)


def exp_up(x):
    """Upper bound for exp on [0, 2]."""
    need(0 <= x <= 2)
    t = s = Q(1)
    for j in range(1, 19):
        t = up(t * x / j)
        s += t
    return s + up(t * x / 19 / (1 - x / 20))


def cos_dn(x):
    need(0 <= x <= 2)
    return dn(1 - x**2 / 2 + x**4 / 24 - x**6 / 720)


def sin_up(x):
    need(0 <= x <= 2)
    return up(x - x**3 / 6 + x**5 / 120)


# Upper half of the polygon, in units of 1e-5, from the negative to the
# positive real axis. The lower half is the mirror image.
VERTICES = [(-21740, 0), (-21671, 2174), (-21512, 4361), (-21228, 6566),
            (-20834, 8809), (-20316, 11099), (-19560, 13382), (-18585, 15654),
            (-17696, 18221), (-16162, 20366), (-14858, 23140), (-11595, 29825),
            (993, 33986), (14149, 30916), (22653, 25354), (25526, 22460),
            (28222, 18961), (29974, 16049), (30702, 13402), (30585, 11568),
            (30651, 9535), (31286, 6721), (31835, 3245), (32000, 0)]


class Segment:
    """Enclosures on a segment: u0<=|y|<=u1, e0<=|1-2y|<=e1, z0<=|1+ay|<=z1."""

    def __init__(self, A, B, a):
        (x1, y1), (x2, y2) = A, B
        self.A = A
        self.len2 = (x1 - x2)**2 + (y1 - y2)**2
        self.len = rup(self.len2)
        self.x0, self.x1 = min(x1, x2), max(x1, x2)
        self.y0, self.y1 = min(y1, y2), max(y1, y2)
        self.B = B
        self.u0, self.u1 = self.norm(0, 1)
        self.e0, self.e1 = self.norm(1, -2)
        self.z0, self.z1 = self.norm(1, a)
        need(0 < self.u0 and self.u1 < Q(1, 2) and self.e0 > 0 and self.z0 > 0)

    def norm(self, b, c):
        """Bounds of |b+cy|: the square is a parabola along the segment."""
        v = [(b + c * x)**2 + (c * y)**2 for x, y in (self.A, self.B)]
        return rdn(max(Q(0), min(v) - c * c * self.len2 / 4)), rup(max(v))


def by_blocks(g):
    """Lemma 6(a). Returns (V, mu, tail) with |H|<=V, |H-1|<=mu, or None."""
    s = g.y0 / g.u1                              # sin(arg y) >= s
    if not (g.x1 <= -g.u1 / 2):
        return None
    v = Q('1.38') - Q('.18') * s
    t = up(g.u1 * v)
    b = t
    for _ in range(40):
        if b > 1:
            return None
        b = up(t * exp_up(b))
    b += Q(1, 10**6)
    if t * exp_up(b) > b:
        return None
    mu = 2 * (b - t)
    x = rup(max(Q(0), 1 - s * s))
    h2 = max(0, min(v, 1 - 2 * s * s + mu))
    h3 = max(0, min(v * v, 4 * x**3 - 3 * x + mu * (v + 1)))
    if mu / v - 2 * g.u1**2 * (v - h2) - 3 * g.u1**3 * (v * v - h3) > 1 - 1 / v:
        return None
    return v, mu, b - t - t * t


def by_labels(g):
    """Lemma 6(b), (c). Returns (M, c, D): |p|<=M, Re p>=-cM, |D|>=D."""
    T = up(g.u1 / g.e0)
    if g.x0 >= 2 * g.u1**2:                      # Re t >= 0 on the segment
        cmin = (g.x0 - 2 * g.u1**2) / (g.u1 * g.e1)
        cmax = min(Q(1), max(Q(0), (g.x1 - 2 * g.u0**2) / (g.u0 * g.e0)))
        smin = g.y0 / (g.u1 * g.e1)
        smax = min(Q(1), g.y1 / (g.u0 * g.e0))
        if T > 1:
            return None
        low = dn(cmin * cos_dn(T) - smax * sin_up(T))   # <= cos(phi+T)
        # delta >= T(1-sin(phi-T))/2, then phi+delta<=pi/2
        delta = up(T * (1 - max(Q(-1), smin * cos_dn(T) - cmax * sin_up(T))) / 2)
        if not (T <= Q(1, 2) or (T <= Q('.785') and cmin >= sin_up(delta))
                or low + 2 * T * min(0, cos_dn(2 * T)) >= 0):
            return None
        return T, Q(0), max(Q(1), 1 / g.e1 - 2 * T * T)
    if T > Q(1, 2) or g.y0 <= 0:
        return None
    c = max(Q(0), up((2 * g.u1**2 - g.x0) / (g.u0 * g.e0)))   # -cos(phi)<=c
    s = dn(g.y0 / (g.u1 * g.e1))                              # sin(phi)>=s
    if c > Q('1.2') or s <= 0:
        return None
    M = up(T / s)
    for _ in range(40):
        if M > Q('.78'):
            return None
        M = up(T * exp_up(c * M) / s)
    M += Q(1, 10**6)
    if M > Q('.78') or T * exp_up(c * M) > min(Q(1, 2), M * s):
        return None
    return M, c, s


def segments(a, cut=16):
    P = [(Q(x, 10**5), Q(y, 10**5)) for x, y in VERTICES]
    for A, B in zip(P, P[1:]):
        need(A[0] * B[1] < B[0] * A[1])          # the angle decreases
        N = [tuple(((cut - j) * v + j * w) / cut for v, w in zip(A, B))
             for j in range(cut + 1)]
        for C, D in zip(N, N[1:]):
            yield Segment(C, D, a)


def deletion_tail(a, w, p, q, r):
    """Bound (6.4) for the part of F(z)(H-1)/(1-az) beyond degree r, at w."""
    Y = w / (1 - a * w)
    total = Q(0)
    for g in segments(a):
        c = []
        k = by_blocks(g)
        if k:
            c.append(g.e1 * k[1])
        k = by_labels(g)
        if k:
            M, cc, D = k
            c.append(2 * g.u1 * M * exp_up(cc * M) / D)
        need(c, 'no bound', float(g.x0), float(g.y0))
        X, Z, move = point(g, a)
        pol = rup((1 + p * X - q * (X * X - Z * Z))**2 + (p * Z - 2 * q * X * Z)**2)
        pol += move * (p + 2 * q * g.u1 / g.z0)
        eta = g.norm(1, -1 / Y)[0]
        need(eta > 0 and w * g.z1 < g.u0)
        total += up(up(min(c)) * pol * up(w * g.z1 / g.u0)**r * g.len
                    / (Q('3.14') * g.u0 * eta))
    return total


def point(g, a):
    """z = y/(1+ay) at the first end of the segment, and |z - z_1| <= move."""
    x, y = g.A
    d = (1 + a * x)**2 + (a * y)**2
    return (x + a * (x * x + y * y)) / d, y / d, up(g.len / g.z0**2)


def log_tail(a, w, r):
    """Bound (7.7): partial sums of log(Z/M) at w beyond degree r, in units of C."""
    total = Q(0)
    for g in segments(a):
        m = Q(1)
        for _ in range(60):
            m = up(1 + 2 * g.u1**2 * m * m)
        m += Q(1, 10**4)
        need(1 + 2 * g.u1**2 * m * m <= m)       # |J| <= m
        c = []
        k = by_blocks(g)
        if k:
            v, _, tail = k
            den = 1 - 2 * v * m * g.u1**2
            if den > 0:
                c.append(2 * m * tail * g.z1 / den)
        k = by_labels(g)
        if k:
            M, cc, D = k
            V = 1 / (g.e0 * D)
            B = M * exp_up(2 * cc * M)
            den = 1 - 2 * V * m * g.u1**2
            if den > 0:
                c.append(3 * B * g.u1**2 * V * V * m * g.z1 / den)
        need(c, 'no bound', float(g.x0), float(g.y0))
        X, Y, move = point(g, a)
        gap = rdn((X - min(max(X, Q(0)), w))**2 + Y * Y) - move
        need(gap > 0)                            # distance from [0,w]
        total += up(up(min(c)) * w * up(w * g.z1 / g.u0)**r * g.len
                    / (g.u0 * g.z0 * gap * Q('3.14')))
    return total / (r + 1)
