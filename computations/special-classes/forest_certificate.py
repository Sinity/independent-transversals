#!/usr/bin/env python3
"""The computation in the proof of Theorem B.1 of "When are there at least 2d^n independent transversals?".

Four polynomials in five variables are nonnegative on the unit cube: c <= 1/4 (I) or c >= 1/4 (II), and
S has probability exactly 1/2 (F1) or no label at the vertex (0, 0) (F2). w0, ..., w3 are the probabilities of the
vertices in S, z is tau, zb is the mean of xi, al is alpha'.

Method: Bernstein coefficients on the cube; if all are >= 0, the polynomial is >= 0. A box with a negative
coefficient would be bisected; this does not happen here. All numbers are exact.
Usage: python3 forest_certificate.py
"""
import sys, itertools, time
from fractions import Fraction as Q
from math import comb, lcm

NV = 5
class P:
    """polynomial in NV variables, dict exponent tuple -> Fraction"""
    def __init__(s, d=None): s.d = {k: v for k, v in (d or {}).items() if v != 0}
    @staticmethod
    def const(c): return P({(0,) * NV: Q(c)})
    @staticmethod
    def var(i): return P({tuple(1 if j == i else 0 for j in range(NV)): Q(1)})
    def __add__(s, o):
        o = o if isinstance(o, P) else P.const(o); r = dict(s.d)
        for k, v in o.d.items(): r[k] = r.get(k, 0) + v
        return P(r)
    __radd__ = __add__
    def __neg__(s): return P({k: -v for k, v in s.d.items()})
    def __sub__(s, o): return s + (-(o if isinstance(o, P) else P.const(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        o = o if isinstance(o, P) else P.const(o); r = {}
        for k1, v1 in s.d.items():
            for k2, v2 in o.d.items():
                k = tuple(a + b for a, b in zip(k1, k2)); r[k] = r.get(k, 0) + v1 * v2
        return P(r)
    __rmul__ = __mul__
    def __truediv__(s, c): return s * Q(1, c)
    def __call__(s, *x):
        t = Q(0)
        for k, v in s.d.items():
            for xi, ki in zip(x, k): v = v * xi ** ki
            t += v
        return t

def regime_I(c, w0, w1, w2, w3, z):
    e = w1 / 2 + w2 / 2 + 2 * c * w3 + 2 * z; zb = c * (w2 + w3) + z
    al = c * (1 - c) + e * (c + e) - (1 + e) * zb
    return al * (2 * w0 + 3 * w1 + w2 + 2 * (1 - 2 * c) * w3) + (c + c * c) * (w2 + 2 * (1 - 2 * c) * w3 - 3 * w1)

def regime_II(c, w0, w1, w2, w3, z):
    e = (1 - 2 * c) * w1 + w2 / 2 + w3 / 2 + 2 * z; zb = (c - Q(1, 4)) * w2 + w3 / 4 + z
    al = c * (1 - c) + e * (c + e) - (1 + e) * zb; k = (1 + c) * (1 - 2 * c)
    return w0 * al + (w3 / 4) * (2 * al + k) + 3 * (c * w1 + w2 / 4) * (2 * al - k)

def params(regime, face, t, x1, x2, x3, s):
    """the point (c, w0, w1, w2, w3, z) for cube coordinates; works for numbers and for polynomials"""
    c = t / 4 if regime == "I" else Q(1, 4) + t / 4
    zc = c if regime == "I" else Q(1, 4)
    if face == "F1":                       # sigma = 1/2;  x1, x2, x3 = a, b, g
        w1 = x1 / 2; w2 = (1 - x1) * x2 / 2; w3 = (1 - x1) * (1 - x2) * x3 / 2; w0 = (1 - x1) * (1 - x2) * (1 - x3) / 2; z = zc * s / 2
    else:                                  # w0 = 0, sigma = (1 + r)/2;  x1, x2, x3 = r, a, b
        sig = (1 + x1) / 2; w1 = sig * x2; w2 = sig * (1 - x2) * x3; w3 = sig * (1 - x2) * (1 - x3); w0 = 0 * t; z = zc * (1 - sig) * s
    return c, w0, w1, w2, w3, z

def polys():
    v = [P.var(i) for i in range(NV)]
    return {(reg, face): (regime_I if reg == "I" else regime_II)(*params(reg, face, *v)) for reg in ("I", "II") for face in ("F1", "F2")}

class T:
    """dense tensor with integer or Fraction entries, flat list in row-major order"""
    def __init__(s, shape, data): s.shape, s.data = tuple(shape), data
    def strides(s):
        st = [1] * NV
        for i in range(NV - 2, -1, -1): st[i] = st[i + 1] * s.shape[i + 1]
        return st
    def apply(s, M, ax):
        """multiply by the square matrix M along axis ax"""
        st = s.strides()[ax]; n = s.shape[ax]; out = [0] * len(s.data); rows = [[(j, m) for j, m in enumerate(r) if m] for r in M]
        for base in range(len(s.data)):
            if (base // st) % n: continue
            line = [s.data[base + j * st] for j in range(n)]
            for i in range(n):
                out[base + i * st] = sum(m * line[j] for j, m in rows[i])
        return T(s.shape, out)

def bernstein(p):
    """integer Bernstein tensor of p on [0,1]^NV (a positive multiple)"""
    deg = [max((k[i] for k in p.d), default=0) for i in range(NV)]; shape = [d + 1 for d in deg]
    A = T(shape, [Q(0)] * __import__("math").prod(shape)); st = A.strides()
    for k, val in p.d.items(): A.data[sum(ki * si for ki, si in zip(k, st))] = val
    for ax, n in enumerate(deg):           # power basis -> Bernstein basis along each axis
        A = A.apply([[Q(comb(i, j), comb(n, j)) if j <= i else Q(0) for j in range(n + 1)] for i in range(n + 1)], ax)
    den = 1
    for x in A.data: den = lcm(den, x.denominator)
    return T(shape, [int(x * den) for x in A.data]), deg

SPLIT = {}
def split(B, ax):
    """de Casteljau at the midpoint along axis ax; returns the two halves (each a positive multiple)"""
    n = B.shape[ax] - 1
    if n not in SPLIT:
        SPLIT[n] = ([[comb(i, j) * 2 ** (n - i) if j <= i else 0 for j in range(n + 1)] for i in range(n + 1)],
                    [[comb(n - i, j - i) * 2 ** i if j >= i else 0 for j in range(n + 1)] for i in range(n + 1)])
    return B.apply(SPLIT[n][0], ax), B.apply(SPLIT[n][1], ax)

def certify(B, maxboxes):
    """returns (boxes certified, deepest depth, list of boxes given up, counterexample or None)"""
    stack = [(B, tuple((Q(0), Q(1)) for _ in range(NV)), 0)]; done = 0; deepest = 0; hard = []; work = 0
    st = B.strides(); corners = [(cn, sum((B.shape[i] - 1) * st[i] for i in range(NV) if cn[i])) for cn in itertools.product((0, 1), repeat=NV)]
    while stack:
        B, box, depth = stack.pop(); work += 1; deepest = max(deepest, depth)
        if min(B.data) >= 0: done += 1; continue
        for cn, pos in corners:
            if B.data[pos] < 0: return done, deepest, hard, tuple(box[i][cn[i]] for i in range(NV))
        if work > maxboxes: hard.append(box); continue
        # bisect the widest axis among those along which the negative coefficients vary; ties to the first
        ax = max(range(NV), key=lambda i: (box[i][1] - box[i][0], -i))
        mid = (box[ax][0] + box[ax][1]) / 2; L, R = split(B, ax)
        stack.append((L, box[:ax] + ((box[ax][0], mid),) + box[ax + 1:], depth + 1)); stack.append((R, box[:ax] + ((mid, box[ax][1]),) + box[ax + 1:], depth + 1))
    return done, deepest, hard, None

if __name__ == "__main__":
    maxboxes = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    for key, p in polys().items():
        t0 = time.time(); B, deg = bernstein(p); done, deepest, hard, bad = certify(B, maxboxes)
        msg = f"{key[0]} {key[1]}: degrees {deg}, {done} boxes certified, deepest bisection {deepest}"
        if bad is not None: msg += f"; NEGATIVE VALUE at cube point {[str(x) for x in bad]}"
        elif hard: msg += f"; {len(hard)} boxes NOT certified, e.g. {[(str(a), str(b)) for a, b in hard[0]]}"
        else: msg += "; polynomial >= 0 on the cube: PROVED"
        print(msg, f"({time.time() - t0:.0f} s)", flush=True)
