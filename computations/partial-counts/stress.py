"""Compares the statements and lemmas of the paper with explicit systems.

Evidence only, in floating point: python3 stress.py SEED COUNT. For every
quantity the least slack over all systems is printed; it must not be negative
beyond rounding.
"""
import cmath
import random
import sys
from itertools import combinations, product
from math import comb, exp, log, prod, sqrt

a, w, p, q, tau = .6, .2155, .264821, .683883, 53 / 130
A, Y = 2 + a, w / (1 - a * w)
DEG = 30
slack = {}


def note(name, x, scale=1.0):
    x /= max(1.0, abs(scale))
    slack[name] = min(slack.get(name, 1e9), x)


# ----- systems: rows are lists of masses with sum 2, conflicts a set of pairs
def random_system(rng):
    n = rng.randint(3, 6)
    k = rng.randint(2, 3)
    rows = []
    for _ in range(n):
        c = sorted(rng.random() for _ in range(k - 1))
        rows.append([2 * (y - x) for x, y in zip([0] + c, c + [1])])
        if rng.random() < .5:
            rows[-1] = [1.0, 1.0] if k == 2 else [1.0, .5, .5]
    lab = [(i, x) for i in range(n) for x in range(k)]
    load = dict.fromkeys(lab, 0.0)
    conf = set()
    pairs = [(x, y) for x, y in combinations(lab, 2) if x[0] != y[0]]
    rng.shuffle(pairs)
    if rng.random() < .5:                       # start from the ring order
        pairs.sort(key=lambda e: (e[1][0] - e[0][0]) % n not in (1, n - 1))
    for x, y in pairs:
        mx, my = rows[x[0]][x[1]], rows[y[0]][y[1]]
        if load[x] + my <= 1 + 1e-12 and load[y] + mx <= 1 + 1e-12 and rng.random() < .93:
            conf |= {(x, y), (y, x)}
            load[x] += my
            load[y] += mx
    return rows, conf


def ring(n):
    return ([[1.0, 1.0] for _ in range(n)],
            {e for i in range(n) for e in (((i, 1), ((i + 1) % n, 0)),
                                           (((i + 1) % n, 0), (i, 1)))})


def analyse(rows, conf):
    """N[U]: mass of compatible choices on all rows of U; c[U]: connected part."""
    n = len(rows)
    N = [0.0] * (1 << n)

    def go(i, mask, chosen, m):
        if i == n:
            N[mask] += m
            return
        go(i + 1, mask, chosen, m)
        for x, mu in enumerate(rows[i]):
            if all(((i, x), y) not in conf for y in chosen):
                go(i + 1, mask | 1 << i, chosen + [(i, x)], m * mu)
    go(0, 0, [], 1.0)
    c = [0.0] * (1 << n)
    for U in range(1, 1 << n):
        first = U & -U
        rest = U ^ first
        s, tot = rest, 0.0
        while s:                                 # blocks with the first row
            s = (s - 1) & rest
            tot += c[s | first] * N[rest ^ s]
        c[U] = N[U] - tot
    b = [abs(x) if bin(U).count('1') > 1 else 0.0 for U, x in enumerate(c)]
    for U, x in enumerate(c):
        k = bin(U).count('1')
        if k > 1:
            note('sign of connected sums', x * (-1)**(k - 1) + 1e-300)
    return N, b


# ----- power series in z, coefficients up to DEG
def mul(f, g):
    h = [0.0] * (DEG + 1)
    for i, x in enumerate(f):
        if x:
            for j in range(DEG + 1 - i):
                h[i + j] += x * g[j]
    return h


def slog(f):
    g = [0.0] * (DEG + 1)
    for m in range(1, DEG + 1):
        g[m] = f[m] - sum(j * g[j] * f[m - j] for j in range(1, m)) / m
    return g


def sexp(g):
    f = [1.0] + [0.0] * DEG
    for m in range(1, DEG + 1):
        f[m] = sum(j * g[j] * f[m - j] for j in range(1, m + 1)) / m
    return f


def inv(f):
    g = [1 / f[0]] + [0.0] * DEG
    for m in range(1, DEG + 1):
        g[m] = -sum(f[j] * g[m - j] for j in range(1, m + 1)) / f[0]
    return g


def pad(f):
    return (list(f) + [0.0] * (DEG + 1))[:DEG + 1]


YZ = [0.0] + [a**(j - 1) for j in range(1, DEG + 1)]       # y(z)


def tilt(f):
    out, power = [0.0] * (DEG + 1), pad([1.0])
    for x in f:
        out = [s + x * t for s, t in zip(out, power)]
        power = mul(power, YZ)
    return out


def blocks(b, S, only_pairs=False):
    """The polynomial Z(S;y) by increasing degree."""
    memo = {0: [1.0]}

    def Z(S):
        if S in memo:
            return memo[S]
        first = S & -S
        rest = S ^ first
        out = [0.0] * (bin(S).count('1') + 1)
        for i, x in enumerate(Z(rest)):
            out[i] += x
        s = rest
        while s:
            k = bin(s).count('1') + 1
            x = b[s | first]
            if x and (k == 2 or not only_pairs):
                for i, v in enumerate(Z(rest ^ s)):
                    out[i + k] += (-1)**(k - 1) * x * v
            s = (s - 1) & rest
        memo[S] = out
        return out
    return Z(S)


def ring_Z(n):
    """Sum over matchings of the n-cycle, weight -y^2 per edge."""
    f = [0.0] * (n + 1)
    for m in range(n // 2 + 1):
        f[2 * m] = (-1)**m * n / (n - m) * comb(n - m, m)
    return f


def ev(f, y):
    v = 0
    for x in reversed(f):
        v = v * y + x
    return v


def R(n, k):
    return 2 * n / (2 * n - k) * comb(2 * n - k, k)


MATCH = [0.0] * 4 + [0.0] * (DEG - 3)
for i in range(2, DEG // 2 + 1):
    MATCH[2 * i] = comb(2 * i, i) * (2**i / (i + 1) - 1) / (2 * i)

BOUNDARY = [(-.2174, 0), (-.20316, .11099), (-.17696, .18221), (-.11595, .29825),
            (.00993, .33986), (.14149, .30916), (.22653, .25354), (.28222, .18961),
            (.30585, .11568), (.31286, .06721), (.32, 0)]


def test(system, copies):
    rows, conf = system
    n0 = len(rows)
    N, b = analyse(rows, conf)
    full = (1 << n0) - 1
    size = [bin(U).count('1') for U in range(full + 1)]
    e = {U: b[U] for U in range(full + 1) if size[U] == 2}
    D = n0 - sum(e.values())
    C = [sum(x for U, x in enumerate(b) if size[U] == j) for j in range(n0 + 1)] + [0.0] * 6
    L = sum(x * max(0, 1 - x) for x in e.values())
    tree = [0, 1] + [j**(j - 1) / prod(range(1, j + 1)) for j in range(2, 9)]
    note('(3.1) links', 2 * D + 9 / 7 * C[3] + 17 / 14 * (4 / 3 * C[3] - C[4]) - L)
    note('(3.1) links, second form', 2 * D + 9 / 4 * C[3] - L)
    for j in range(3, n0 + 1):
        note('(2.4) global masses', 2 * tree[j] / j * C[3] - C[j])
        note('(2.4) global steps', j * C[j] - 2 * C[j + 1])
        for i in range(n0):
            m = [sum(x for U, x in enumerate(b) if size[U] == r and U >> i & 1)
                 for r in (2, 3, j - 1, j)]
            note('(2.5) rooted masses', min(tree[j] * m[0], 2 * tree[j] / 3 * m[1],
                                            j / 2 * m[2]) - m[3])
    Z, M = blocks(b, full), blocks(b, full, True)
    ZT, MT = tilt(Z), tilt(M)
    h = [x - y for x, y in zip(slog(ZT), slog(MT))]
    lm = [x - y for x, y in zip(slog(pad(M)), slog(pad(ring_Z(n0))))]
    for m in range(1, DEG + 1):
        note('(4.1) matchings', lm[m] - (D if m == 2 else 0) + L * MATCH[m])

    # one-row deletions on the full system
    F = pad([1, p - A, -(A * p + q), A * q])
    Pw = 1 + p * w - q * w * w
    for i in range(n0):
        Zi = blocks(b, full ^ 1 << i)
        Hz = mul(tilt(Zi), inv(ZT))
        Hz = mul(Hz, [a**j for j in range(DEG + 1)])
        W = mul(F, Hz)
        s = 0
        for r in range(DEG + 1):
            s += W[r] * w**r
            if r >= 3:
                note('(6.2) deletion prefixes', (1 - tau) * Pw - s)
        for x, yy in BOUNDARY:
            for f in (1, .7):
                y = complex(x, yy) * f
                H = ev(Zi, y) / ev(Z, y)
                note('nonzero in the polygon', abs(ev(Z, y)))
                if abs(y) <= .2174:
                    note('Lemma 6(a)', 1.38 - abs(H))

    # logarithm: prefixes of the lowered series, (7.1)
    y2 = tilt([0, 0, 1])
    PM = tilt(MATCH)
    s = 0.0
    for r in range(DEG + 1):
        s += (h[r] + D * y2[r] - L * PM[r]) * w**r
        if r >= 5:
            note('(7.1) logarithm', s - .82 * D * w**2 - .10 * C[3] * w**3, D + C[3])

    # unions of copies: ratios, partial counts and stability
    for c in copies:
        n = c * n0
        lz = [c * x for x in slog(ZT)]
        lr = slog(tilt(ring_Z(n)))
        T = pad([1.0])
        base = pad([sum(N[U] for U in range(full + 1) if size[U] == j) for j in range(n0 + 1)])
        for _ in range(c):
            T = mul(T, base)
        for k in range(3, min(n, DEG) + 1):
            if 130 * k > 53 * n + 260 and k > 6:
                break
            note('Theorem 1', log(T[k] / R(n, k)))
            if 130 * k <= 53 * n + 94:
                bound = (.18 * D * c * k * (k - 1) / n**2
                         + .01 * C[3] * c * k * (k - 1) * (k - 2) / n**3)
                note('Theorem 3', log(T[k] / R(n, k)) - bound)
                for th in (0, .5, 1):
                    g = [th * x + (1 - th) * y for x, y in zip(lz, lr)]
                    f = sexp([(0 if j == 0 else ((n - k + 1) * A**j - n * a**j) / j) + x
                              for j, x in enumerate(g)])
                    note('extraction', 1e-9 - abs(f[k] / (T[k] if th == 1 else R(n, k)) - 1)
                         if th != .5 else 1)
                    for m in range(1, k - 1):
                        note('(6.1) ratios', w - f[m - 1] / f[m])


def main():
    rng = random.Random(int(sys.argv[1]))
    count = int(sys.argv[2])
    for n in range(3, 7):
        test(ring(n), (1, 4))
    for i in range(count):
        test(random_system(rng), (1, 2, rng.choice((3, 5, 8))))
    for name, x in slack.items():
        print('%-28s %.3e' % (name, x))
    assert min(slack.values()) > -1e-7


if __name__ == '__main__':
    main()
