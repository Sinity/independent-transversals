"""Interval certificate for the ring bound at conflict strengths 0 < u <= 18/25.
It proves the numerical statements of Theorem 1.1 in Section 7 of soft-ring.tex.
The second part proves those of Theorem 1.5 in the same section, for 18/25 <= u <= 1 and
z >= 9/10 (u - 18/25).

u = v = 4 p^2/(1+p^2)^2, 0 < p <= PMAX, and r = p x, 0 < x <= 1.
Every quantity is enclosed by integers over 2^BITS with outward rounding.
Powers of p are divided out, so the first cell may start at p = 0.
No floating point number enters a proof step. Floats only propose eps.
"""
import sys
BITS = 80
ONE = 1 << BITS

class I:
    __slots__ = ("a", "b")
    def __init__(s, a, b): s.a = a; s.b = b
    def __add__(s, o): return I(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return I(s.a - o.b, s.b - o.a)
    def __mul__(s, o):
        if s.a >= 0 and o.a >= 0:
            return I((s.a * o.a) >> BITS, -((-s.b * o.b) >> BITS))
        t = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return I(min(t) >> BITS, -((-max(t)) >> BITS))
    def __truediv__(s, o):
        assert o.a > 0
        lo = s.a << BITS; hi = s.b << BITS
        return I(lo // (o.b if lo >= 0 else o.a), -((-hi) // (o.a if hi >= 0 else o.b)))
    def pos(s): return I(max(0, s.a), max(0, s.b))

def q(n, d=1): return I((n << BITS) // d, -((-n << BITS) // d))
def hull(lo, hi): return I(lo.a, hi.b)
Z, U1 = q(0), q(1)
two, half = q(2), q(1, 2)
KMAX = 16
INVF = [None]
f = 1
for k in range(1, KMAX + 4):
    f *= k; INVF.append(q(1, f))
INT = [q(k) for k in range(64)]

def expo(y):
    """exp(y) for 0 <= y < 2"""
    assert y.a >= 0 and y.b < 2 * ONE
    t = U1; s = U1
    for k in range(1, 24):
        t = t * y / INT[k]; s = s + t
    # remaining geometric tail, ratio below 2/24
    return I(s.a, s.b + (t.b * 2) + 1)

def tail(kind, w, beta, gam, M, p2, start):
    """sum_{k>=start} [w beta^k - (-gam)^k]_+ M^(k-start') / k!, with the powers
    beta = p2*beta^, gam = p2*gam^ and p2^2 divided out.
    kind 'K': exponent k-2 (start 3);  kind 'b': exponent k-1 (start 2)."""
    s = Z
    bk = beta * beta; gk = gam * gam; pw = U1
    Mp = U1 if kind == 'K' else M
    for k in range(2, KMAX + 1):
        if k >= start:
            term = (w * bk + gk) if k % 2 else (w * bk - gk).pos()
            s = s + term * pw * Mp * INVF[k]
        bk = bk * beta; gk = gk * gam; pw = pw * p2; Mp = Mp * M
    # k > KMAX: successive ratios at most p2*max(beta,gam)*M/17 < 1/2
    big = I(0, max(beta.b, gam.b))
    assert (p2 * big * M).b < 8 * ONE
    rest = (bk + gk) * pw * Mp * INVF[KMAX + 1] * two
    return I(s.a, s.b + max(0, rest.b))

def cell(P, X, late, start=[0.0]):
    """returns lower bounds (GD^,GS^) or an upper bound LS^ for the integrands in x"""
    p2 = P * P; kap = two / (U1 + p2)
    v = p2 * kap * kap
    x2 = X * X; r2 = p2 * x2
    be = kap * X                     # beta = p2*be
    ga = kap * (kap - X)             # gamma = p2*ga
    beta = p2 * be; a = U1 - beta
    Ch = kap * (U1 - r2)             # C = Ch/x
    ch = kap * (U1 + r2)             # c = ch/x
    # d_m = p^(2m+2) * dh[m]
    geo = U1; pr = U1; dh = {}
    xm = X                           # x^(2m+1)
    for m in range(1, 10):
        pr = pr * r2; geo = geo + pr; xm = xm * x2
        dh[m] = kap * xm / geo
    pp = [U1, p2]
    for _ in range(10): pp.append(pp[-1] * p2)
    d = lambda m: pp[m + 1] * dh[m]
    C = Ch / X if X.a > 0 else None
    if not late:
        L = X / Ch
        d2h = pp[1] * dh[2]          # d_2 = p2^2 * d2h
        w = a + d(2)
        # K = p2^2 * Kh.  d2*beta^3 correction kept separate from the signed tail
        Kh = half * (ga * ga - w * be * be - v * (U1 + r2) * d2h) \
             - tail('K', a, be, ga, L, p2, 3) \
             - d(2) * be * be * be * p2 * L / (q(6) * (U1 - beta * L / q(4)))
        if Kh.a <= 0: return None
        e = U1 / expo(beta * L)
        g1 = (be - p2 * d2h) * e     # (beta-d2)exp(-beta L) = p2*g1
        # both next checks have a common factor x, divided out: d_2 = p2^2*x*d2x
        d2x = p2 * kap * x2 * x2 / (U1 + r2 + r2 * r2)
        if ((kap - p2 * d2x) * e).a < (two * p2 * d2x).b: return None
        # (beta-d2)/U >= K/c ; use 1/U >= C
        if ((kap - p2 * d2x) * Ch * ch).a < (p2 * Kh * X).b: return None
        Ah = g1 - p2 * d2h
        B0 = Ch + two * X * d(2)
        P0 = e * Kh * x2 / ((Ch + X * d(1)) * ch)
        t1 = U1 + L / a; t2 = U1 + v * L / a
        c1 = a / (t1 * t2); c2 = U1 / ((two + L) * (U1 + v * L))
        chi = I(min(c1.a, c2.a), min(c1.b, c2.b))
        E0 = ga * kap * kap * chi * x2 / (ch * ch)
        S0 = I(P0.a + E0.a, P0.a + E0.a)      # monotone in P0+E0: keep the lower value
        GD = Ch / (B0 * ch) * Ah
        GS = Ch / (B0 * (B0 + two * X * pp[2] * S0)) * S0
        return GD.a, GS.a
    # late part; eps = p2^2*eh
    # any eh passing the test below is valid; search for a small one
    guess = start[0]                 # the value of the cell before
    for _ in range(40):
        eh = q(int(guess * 10**9) + 1, 10**9)
        eps = pp[2] * eh
        bep = be + p2 * eh; gap = ga - p2 * eh; b = a - eps
        if gap.a < 0 or (Ch - two * eps * X).a <= 0: return None
        M = X / (Ch - two * eps * X)
        need = tail('b', b, bep, gap, M, p2, 2)
        if (eh * (Ch / X - eps)).a >= need.b: break
        guess = 1.01 * need.b / (Ch / X - eps).a
    else:
        return None
    if (eh * (Ch / X - eps)).a < need.b: return None
    start[0] = guess
    # eta := 2 d_2 is admissible
    if (bep / expo(p2 * bep * M)).a < (two * p2 * p2 * dh[2]).b: return None
    d2t = pp[2] * dh[2]                       # d_2 = p2*d2t
    E = expo(beta * M)
    if (kap * kap * X / ch).a < (two * d2t).b: return None        # v/c
    if (be * (U1 - r2)).a < (two * d2t).b: return None
    if (be * M * (eps + d(2)) + two * d2t * E).b > (be - d2t).a: return None
    # q_m = p2^2 * qh
    g0h = be * M / (U1 + beta * M)            # gamma0 = p2*g0h
    g0 = p2 * g0h
    if (two * g0).b >= ONE: return None
    Tt = tail('K', a, be, ga, M, p2, 3)
    V = 0; best = 0
    for m in range(2, 10):
        dm = d(m); D = d(m - 1); U = X / (Ch + X * D)
        fm = q(m - 2, m) if m < 9 else U1
        Km = half * ((a + dm) * be * be - ga * ga)
        if m > 2: Km = Km + half * v * (U1 + r2) * pp[m - 2] * dh[m - 1]
        Km = (Km + fm * (Tt + dm * be * be * be * p2 * M / (q(6) * (U1 - beta * M / q(4))))).pos()
        qm = Km * M * M
        if m > 2: qm = qm + be * g0h * (M - U).pos() * (eps + D)
        qm = qm / (U1 + beta * U)
        if m < 9:
            V = (two * g0 * I(0, V) + qm).b
            best = max(best, V)
        else:
            best = max(best, (qm / (U1 - two * g0)).b)
    return (M / X * I(0, best)).b

def strip(P, N, end=None):
    """sum over the first end x cells; early as long as it certifies, then late"""
    GD = GS = LS = 0; late = False; sw = None; guess = [0.0]
    for i in range(end or N):
        X = hull(q(i, N), q(i + 1, N))
        if not late:
            t = cell(P, X, False)
            if t is not None:
                GD += t[0]; GS += t[1]; continue
            late = True; sw = i
        t = cell(P, X, True, guess)
        if t is None: return ("fail", i)
        LS += t
    # Riemann sums have width 1/N
    return GD // N, GS // N, -((-LS) // N), sw

def last(P, N):
    """i with r0 <= p i/N, and k with r0 >= p k/N, for all p in P, where r0 belongs to
    z = 9/10 (u - 18/25). As w(r+1/r) = 2+z decreases in r < 1, it is enough that
    w(px + 1/(px)) is <= 2+z at x = i/N and >= 2+z at x = k/N."""
    p2 = P * P; kap = two / (U1 + p2); v = p2 * kap * kap
    bound = two + q(9, 10) * (v - q(18, 25))
    val = lambda i: kap * (p2 * q(i, N) + q(N, i))
    i = N                             # z >= 0, so r0 <= r1 = p
    while i > 1 and val(i - 1).b <= bound.a: i -= 1
    k = i
    while val(k).a < bound.b: k -= 1
    return i, k

def part_two():
    """G >= .02 u D + .0001 u^2 S, on cells of the width 25/10^4 or less"""
    lo, den, cells = 5550, 10**4, 0
    minD = minS = None
    while lo < den:
        fine = lo < 7000
        hi = min(lo + (12 if fine else 25), den); N = 800 if fine else 400
        while True:
            P = hull(q(lo, den), q(hi, den)); i, k = last(P, N)
            r = strip(P, N, i); cells += i
            if r[0] != "fail" and r[3] <= k and 10000 * (r[1] - r[2]) >= 16 * ONE and 100 * r[0] >= 4 * 2 * ONE: break
            if N < 800: N *= 2
            elif hi - lo > 1: hi = lo + (hi - lo) // 2
            else: raise SystemExit(("failed", lo, hi, i, r))
        cD, cS = r[0] / ONE / 4, (r[1] - r[2]) / ONE / 16
        print(f"p in [{lo},{hi}]/{den} N={N} end {i} switch {r[3]}  D {cD:.5f} u  S {cS:.6f} u^2", flush=True)
        minD = min(minD or 9, cD); minS = min(minS or 9, cS); lo = hi
    print("certified for 18/25 <= u <= 1, z >= 9/10 (u - 18/25); smallest coefficients", minD, minS, "cells", cells)

if __name__ == "__main__":
    if not __debug__: raise SystemExit("run with assertions")
    if sys.argv[1:] == ["2"]: part_two(); raise SystemExit
    PMAX = (5550, 10000)
    lo = 0; den = 10**4; step = 100; N0 = 200
    p = PMAX[0] / PMAX[1]
    # u at the end point is at least 18/25
    from fractions import Fraction as Q
    pm = Q(*PMAX); assert 4 * pm**2 / (1 + pm**2)**2 >= Q(18, 25)
    minD = minS = None; cells = 0
    while lo < PMAX[0]:
        hi = min(lo + step, PMAX[0]); N = N0
        while True:
            P = hull(q(lo, den), q(hi, den))
            r = strip(P, N); cells += N
            ok = r[0] != "fail" and r[1] > r[2]
            if ok:
                # u <= 4p^2 and u^2 <= 16p^4: coefficients per u and u^2 (floats for display)
                cD, cS = r[0] / ONE / 4, (r[1] - r[2]) / ONE / 16
                # G >= .06 u D + .0003 u^2 S, exactly
                ok = 10000 * (r[1] - r[2]) >= 16 * 3 * ONE and 100 * r[0] >= 4 * 6 * ONE
                # cells that meet u <= 1/2: G >= .076 u D + .005 u^2 S.
                # 4p^2/(1+p^2)^2 <= 1/2 means p <= sqrt 2 - 1, i.e. (p+1)^2 <= 2.
                if (lo + den)**2 <= 2 * den**2:
                    ok = ok and 1000 * (r[1] - r[2]) >= 16 * 5 * ONE and 1000 * r[0] >= 4 * 76 * ONE
            if ok: break
            if hi - lo > 1 and (N >= 800 or r[0] == "fail" and hi - lo > 4):
                hi = lo + max(1, (hi - lo) // 2)
            else:
                N *= 2
                if N > 6400: raise SystemExit(("failed", lo, hi, r))
        print(f"p in [{lo},{hi}]/{den} N={N} switch {r[3]}  D {cD:.5f} u  S {cS:.6f} u^2", flush=True)
        minD = min(minD or 9, cD); minS = min(minS or 9, cS)
        step = max(1, min(200, (hi - lo) * 2)); lo = hi
    print("certified through u = 18/25; smallest coefficients", minD, minS, "cells", cells)
    if sys.argv[1:] != ["1"]: part_two()
