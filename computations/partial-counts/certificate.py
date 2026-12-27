"""The finite computations in the proof of Theorems 1 and 3.

Section numbers refer to paper/partial-counts.pdf. Numbers are fractions or
integer multiples of 2^-160 rounded in the safe direction. Floating point is
used for printing only. The bounds stated in the paper are asserted. About 5 s.
"""
from fractions import Fraction as Q
from math import comb, factorial, floor, ceil
from contour import need, up, dn, rup, deletion_tail, log_tail

a, w, p, q = Q('.6'), Q('.2155'), Q('.264821'), Q('.683883')
tau = Q(53, 130)
A, Y = 2 + a, w / (1 - a * w)
P = [Q(1), p * w, -q * w * w]                       # P(z) at w, by degree
F = [Q(1), (p - A) * w, -(A * p + q) * w * w, A * q * w**3]   # (1-Az)P(z)
Psum = [sum(P[:i + 1]) for i in range(3)]
Fsum = [sum(F[:i + 1]) for i in range(4)]
pw = Psum[2]
lam, mu = Q(9, 7), Q(17, 14)
sD, sC = Q('.82'), Q('.10')                         # S_j >= sD D' + sC C'
E = Q('2.719')                                      # > e
ONE = 1 << 160


def lo(x):
    return floor(x * ONE)


def hi(x):
    return ceil(x * ONE)


def tree(j):
    """a_j = j^(j-1)/j!"""
    return Q(j**(j - 1), factorial(j))


# ---------------------------------------------------------------- Section 6
def deletion_prefixes(N):
    """Largest upper bound for W_b((i)), 3<=b<=N, from the recurrence (6.3)."""
    cl = [0, lo(a * w)] + [lo(2 * tree(j) * w**j) for j in range(2, N + 1)]
    ch = [0, hi(a * w)] + [hi(2 * tree(j) * w**j) for j in range(2, N + 1)]
    cr = [0, 0, 0] + [lo(2 * tree(j) * w**j * 2 / (j * w)) for j in range(3, N + 1)]
    L, U = [], []

    def mdn(j, x):                                  # c_j x rounded down
        return (cl[j] if x >= 0 else ch[j]) * x // ONE

    def mup(j, x):
        return -((-(ch[j] if x >= 0 else cl[j]) * x) // ONE)

    for b in range(N + 1):
        L.append([lo(Fsum[min(b, 3)])])
        U.append([hi(Fsum[min(b, 3)])])
        for l in range(1, N + 2 - b):
            x = [None] + [L[b - j][l + j - 1] for j in range(1, b + 1)]
            u = [None] + [U[b - j][l + j - 1] for j in range(1, b + 1)]
            low, high = L[b][-1], U[b][-1]
            if b >= 1:
                low += mdn(1, x[1])
                high += mup(1, u[1])
            down = mdn(2, x[2]) if b >= 2 else 0
            high += mup(2, u[2]) if b >= 2 else 0
            more = 0
            for j in range(3, b + 1):
                pay = mup(j, u[j])
                if j >= 5:                          # credit of size j-1
                    pay = max(0, pay - cr[j] * max(0, x[j - 1]) // ONE)
                if j % 2:
                    down -= pay
                    more += -mdn(j, x[j]) if j == 3 else max(0, -mdn(j, x[j]))
                else:
                    down += min(0, mdn(j, x[j]))
                    more += pay
            L[b].append(low + min(0, down))
            U[b].append(high + max(0, more))
            need(U[b][-1] >= max(0, L[b][-1]))
    return max(Q(U[b][1], ONE) for b in range(3, N + 1))


def Qlow(n, k, j):
    """Lower bounds of Q_1, Q_2, Q_3 = Q_r (r>=3) in (6.6)."""
    Ebound = [n * a * w, n * (a * w * Fsum[1] + (a * a + 2) * w * w),
              n * pw * (A * w - tau)]
    out = []
    for r in (1, 2, 3):
        out.append(A * w * (n - k + 1) * sum(P[:r])
                   - sum((k - j - i) * F[i] for i in range(r + 1)) - Ebound[r - 1])
    return out


def affine(f, base, *dirs):
    """Values of the affine map f at base and its slopes along dirs."""
    v = f(*base)
    return v, [[x - y for x, y in zip(f(*[s + t for s, t in zip(base, d)]), v)]
               for d in dirs]


def ratios(N=17, g=Q('.73')):
    top = deletion_prefixes(N)
    cap = (1 - tau) * pw
    print('  prefixes %.6f, allowed %.6f' % (top, cap))
    need(top < Q('.607260') and cap > Q('.607298'))
    # Real value: an empty row has probability at most 1/sqrt(1+4t)
    # = sqrt((1-2Y)/(1+2Y)), by Theorem 3 of [PT] at t = Y/(1-2Y).
    need(Y / (1 - 2 * Y) <= 3)
    tail = deletion_tail(a, w, p, q, N)
    rest = ((1 + (A - p) * w + (A * p + q) * w * w + A * q * w**3)
            * (a * w)**(N - 2) / (1 - a * w))
    print('  tail %.6f, allowed %.6f' % (tail + rest, float(cap - pw * rup((1 - 2 * Y) / (1 + 2 * Y)))))
    need(rest < Q(1, 10**12) and tail + rest < Q('.0078'))
    need(((cap - Q('.0113')) / pw)**2 > (1 - 2 * Y) / (1 + 2 * Y))
    need(cap > tail + rest)
    need(((cap - tail - rest) / pw)**2 > (1 - 2 * Y) / (1 + 2 * Y))
    # Q_r >= 0 for j>=2, n>=3 and k <= tau n + g
    v, (dn_, dj, dk) = affine(lambda n, j, k: Qlow(n, tau * n + g - k, j),
                              (Q(3), Q(2), Q(0)), (1, 0, 0), (0, 1, 0), (0, 0, 1))
    need(min(v) >= 0 and min(dn_ + dj + dk) >= 0)


# ---------------------------------------------------------------- Section 7
def matching_loss():
    """P_m(Y) of (4.2), rounded up."""
    def B(j):
        return 2**j * comb(2 * j, j) // (j + 1)
    need(8 * Y * Y < 1)
    return up(sum(Q(B(j) - comb(2 * j, j), 2 * j) * Y**(2 * j) for j in range(2, 30))
              + Q(B(30), 60) * Y**60 / (1 - 8 * Y * Y))


def log_prefixes(N, parts, Pm):
    """Lower bounds (d,c): S_b >= d D' + c_b C' for 5<=b<=N, from (7.4)."""
    C = [Q(0)] * (N + 1)
    D = Q(1)
    for part in range(1, parts + 1):
        sig = Q(part, parts)
        s = [0, 1, 1] + [sig] * (N - 1)
        cl = [0, lo(a * w)] + [lo(2 * tree(j) * w**j * s[j]) for j in range(2, N + 1)]
        ch = [0, hi(a * w)] + [hi(2 * tree(j) * w**j * s[j]) for j in range(2, N + 1)]
        cr = [0] * 5 + [lo(2 * tree(j) * w**(j - 1) * Q(2, j) * sig) for j in range(5, N + 1)]
        L, U, G = [], [], []

        def mdn(j, x):
            return (cl[j] if x >= 0 else ch[j]) * x // ONE

        def mup(j, x):
            return -((-(ch[j] if x >= 0 else cl[j]) * x) // ONE)

        for b in range(N + 1):
            L.append([ONE])
            U.append([ONE])
            least = None
            for l in range(1, N + 1 - b):
                x = [None] + [L[b - j][l + j - 1] for j in range(1, b + 1)]
                u = [None] + [U[b - j][l + j - 1] for j in range(1, b + 1)]
                low = L[b][-1] + (mdn(1, x[1]) if b else 0)
                high = U[b][-1] + (mup(1, u[1]) if b else 0)
                down = mdn(2, x[2]) if b >= 2 else 0
                high += mup(2, u[2]) if b >= 2 else 0
                more = 0
                for j in range(3, b + 1):
                    pay = mup(j, u[j])
                    if j >= 5:
                        pay = max(0, pay - cr[j] * max(0, x[j - 1]) // ONE)
                    if j % 2:
                        down -= pay
                        more += -mdn(j, x[j]) if j == 3 else max(0, -mdn(j, x[j]))
                    else:
                        down += min(0, mdn(j, x[j]))
                        more += pay
                if l <= 3:
                    least = down if least is None else min(least, down)
                L[b].append(low + min(0, down))
                U[b].append(high + max(0, more))
                need(U[b][-1] >= max(0, L[b][-1]))
            if b <= N - 3:
                G.append((cl[1] * G[-1] // ONE if b else 0) + max(0, least))
            if b < 5:
                continue

            def c(j):
                return 2 * tree(j) / j * w**j

            def low(j):
                return c(j) * Q(L[b - j][j], ONE)

            def high(j):
                return c(j) * Q(U[b - j][j], ONE) if j <= b else Q(0)

            bonus = Q(3, 2) * w**3 * Q(G[b - 3], ONE)
            D = min(D, (w * w - 2 * Pm - bonus) / w**2)
            f = low(3) + bonus - lam * Pm - max(high(4), Q(4, 3) * mu * Pm)
            for j in range(5, b + 1, 2):
                save = 2 * tree(j + 1) / ((j + 1) * tree(j)) * max(0, low(j))
                f += min(0, low(j)) + min(0, save - high(j + 1))
            C[b] += f / parts / w**3
    return D, C


def log_limit(Pm):
    """The same at the full real value: (d, c) of (7.6)."""
    V = Q('1.166792')
    need(V >= 1 + 2 * Y * Y * V * V)
    need(sum(Q(1, factorial(i)) for i in range(7)) + Q(8, 7 * factorial(7)) < E)
    ratio = (E * Y * V)**2
    need(ratio < 1)

    def b(j):
        return 2 * tree(j) * Y**j * V**(j - 1)

    def cost(first):
        return (b(first) + sum(max(0, b(j) - 4 * tree(j) * Y**(j - 1) / j)
                               for j in range(first + 2, first + 32, 2))
                + b(first + 32) / (1 - ratio))
    eta = dn(Y * Y - cost(3) / 2)
    need(eta > 0 and cost(4) <= 3 * Y**3)
    d = w * w - 2 * Pm - 3 * eta * Y**3
    c = Y**3 * (1 + 3 * eta) - lam * Pm - Q(4, 3) * max((Y * V)**4, mu * Pm)
    c += sum(2 * tree(j) / j * min(0, 2 * Y**(j - 1) / (j - 1) - (Y * V)**j)
             for j in range(6, 36, 2))
    c -= 2 * tree(36) / 36 * (Y * V)**36 / (1 - ratio)
    return d / w**2, c / w**3


def logarithm(N=24, parts=32):
    Pm = matching_loss()
    D, C = log_prefixes(N, parts, Pm)
    d, c = log_limit(Pm)
    e = log_tail(a, w, N) / w**3
    print('  prefixes: D %.4f, C %.5f at %d; limit: D %.4f, C %.4f, tail %.4f'
          % (D, min(C[5:]), C.index(min(C[5:])), d, c, e))
    need(D >= Q('.823') and min(C[5:]) >= Q('.102'))
    need(d > Q('.843') and c > Q('.160') and e < Q('.042'))
    need(min(D, d) > sD and min(min(C[5:]), c - e) > sC)
    return C


# ---------------------------------------------------------------- Section 8
dU, cU = 1 + 2 * a * w + 3 * (a * w)**2, 1 + 3 * a * w
dL, cL = dU - w * w, cU - (Q(4, 3) + Q(9, 8)) * w


def strip(C):
    """tau n + .73 < k <= tau n + 2: the factors in T_j, see (8.1)."""
    least = Q(1)
    cases = 0
    for k in range(4, 30):
        for n in range(k, floor(k / tau) + 1):
            if not Q('.73') < k - tau * n <= 2:
                continue
            cases += 1
            q2, q3, q4 = (Qlow(n, k, j) for j in (2, 3, 4))
            q5 = Qlow(n, k, 5)
            need(min(q5) >= 0 and (k == 4 or 1 + min(q4) / (k - 4) > 0))
            d3 = 1 + 2 * a * w + q2[0] / (k - 2)
            up2 = q2[1] + 2 * w * w * n
            d4 = [dL + q2[1] / (k - 2) + d3 * q3[0] / (k - 3),
                  dU + up2 / (k - 2) + d3 * q3[0] / (k - 3)]
            c4 = [cL + q3[0] / (k - 3), cU + q3[0] / (k - 3)]
            need(d3 > 0 and min(d4 + c4) > 0)
            least = min(least, d4[0], c4[0])
            for j in range(5, k + 1):
                r3 = q3[min(j - 3, 3) - 1] / (k - 3)
                r4 = min(0, q4[min(j - 4, 3) - 1]) / (k - 4)
                d = sD + q2[2] / (k - 2) + d3 * r3 + d4[1] * r4
                c = (C[j] if j < len(C) else sC) + r3 + c4[1] * r4
                least = min(least, d, c)
    print('  %d pairs with k<30, least multiplier %.4f' % (cases, least))
    need(cases == 82 and least >= Q('.05') and dL > Q('1.2') and cL > Q('.85'))

    # k >= 30, all n in the strip
    for j, bound in ((2, '-1.23'), (3, '-.79'), (4, '-.357'), (5, '0')):
        v, (s, t) = affine(lambda n, g: Qlow(n, tau * n + 2 - g, j),
                           (Q(0), Q(0)), (1, 0), (0, 1))
        need(min(v) > Q(bound) and min(s + t) >= 0)

    def slack(k):
        n = (k - Q('.73')) / tau
        q2, q3 = Qlow(n, k, 2), Qlow(n, k, 3)
        return (Q('.012') * (k - 2) - q2[0], Q('.244') * (k - 2) - q2[1] - 2 * w * w * n,
                Q('.031') * (k - 3) - q3[0])
    v, (s,) = affine(slack, (Q(30),), (1,))
    need(min(v) > 0 and min(s) > 0)
    need(0 < 1 + 2 * a * w - Q('1.23') / 28 and 1 + 2 * a * w + Q('.012') < Q('1.28'))
    need(dL - Q('1.23') / 28 - Q('1.28') * Q('.79') / 27 > 0)
    need(dU + Q('.244') + Q('1.28') * Q('.031') < Q('1.61'))
    need(cL - Q('.79') / 27 > 0 and cU + Q('.031') < Q('1.43'))
    d = sD - Q('1.23') / 28 - Q('1.28') * Q('.79') / 27 - Q('1.61') * Q('.357') / 26
    c = sC - Q('.79') / 27 - Q('1.43') * Q('.357') / 26
    print('  k>=30: multipliers %.4f and %.5f' % (d, c))
    need(min(d, c) > 0)


# ---------------------------------------------------------------- Section 9
def stability():
    need((1 - A * w) / (1 + (2 - a) * w) > (1 - 2 * w + Q('.262') * w * w)**2)
    need(1 - 2 * w + Q('.262') * w * w > 0)
    # sum_{j=2}^3 p_j w^(j-2) with p_2 = .8, p_3 = -2.32
    need(Q('.8') - Q('2.32') * w > Q('.262'))
    c = [Q(1), Q(-2)]                               # ((1+1.4z)(1-2.6z))p' = -2p
    for j in range(1, 6):
        c.append((((A - (2 - a)) * j - 2) * c[j] + A * (2 - a) * (j - 1) * c[j - 1]) / (j + 1))
    need(c[2:5] == [Q('.8'), Q('-2.32'), Q('.528')] and c[5] < 0 and c[6] < 0)
    # B^2/n^2 <= (2-.131v)^2 + 1.64v increases in v=(k-1)/n < tau; (9.6)
    need(-4 * Q('.131') + 2 * sD > 0 and 3 * sC * tau <= 2 * sD * (2 - Q('.131') * tau))
    top = (2 - Q('.131') * tau)**2 + 2 * sD * tau
    print('  constants %.4f and %.5f' % (sD / top, float(sC) / float(top)**1.5))
    need(Q('.18') * top < sD and Q('.01')**2 * top**3 < sC**2)


if __name__ == '__main__':
    print('Coefficient ratios (Section 6)')
    ratios()
    print('Logarithm (Section 7)')
    C = logarithm()
    print('Last three coefficients (Section 8)')
    strip(C)
    print('Stability (Section 9)')
    stability()
    print('All checks passed.')
