#!/usr/bin/env python3
"""Numerical checks for "Avoiding forbidden pairs at the price of one bit".

Usage: python3 forbidden_pairs_check.py      (standard library only)
Floating point tests. They are not part of the proofs.
"""
import random
from math import log2


def law(rng, n):
    w = [rng.random() ** 2 + .01 for _ in range(n)]
    return [x / sum(w) for x in w]


def quantities(mu, nu, F):
    r = [sum(q for y, q in enumerate(nu) if (x, y) in F) for x in range(len(mu))]
    s = [sum(p for x, p in enumerate(mu) if (x, y) in F) for y in range(len(nu))]
    return r, s, sum(p * a for p, a in zip(mu, r))


def coupling(mu, nu, F, t, steps=4000):
    """The density f of Section 1 for the weight t < 1 on forbidden pairs."""
    X, Y = range(len(mu)), range(len(nu))
    W = [[t if (x, y) in F else 0 for y in Y] for x in X]
    R = [sum(W[x][y] * nu[y] for y in Y) for x in X]
    S = [sum(W[x][y] * mu[x] for x in X) for y in Y]
    a, c = [1.0] * len(mu), [1.0] * len(nu)
    for _ in range(steps):
        a2 = [1 + sum(W[x][y] * c[y] * nu[y] for y in Y) / (1 - R[x]) for x in X]
        c2 = [1 + sum(W[x][y] * a[x] * mu[x] for x in X) / (1 - S[y]) for y in Y]
        change = max(map(abs, [p - q for p, q in zip(a + c, a2 + c2)]))
        a, c = a2, c2
        if change < 1e-13:
            break
    M = sum(p * v for p, v in zip(mu, a))
    assert abs(M - sum(q * v for q, v in zip(nu, c))) < 1e-8 * M
    return M, [[(1 - W[x][y]) * (a[x] + c[y] - 1) / M for y in Y] for x in X]


def least_information(mu, nu, F, steps=6000):
    """Least mutual information of a coupling avoiding F, by alternating scaling."""
    X, Y = range(len(mu)), range(len(nu))
    P = [[0 if (x, y) in F else mu[x] * nu[y] for y in Y] for x in X]
    for _ in range(steps):
        for x in X:
            k = mu[x] / sum(P[x])
            P[x] = [k * v for v in P[x]]
        for y in Y:
            k = nu[y] / sum(P[x][y] for x in X)
            for x in X:
                P[x][y] *= k
    return sum(v * log2(v / (mu[x] * nu[y])) for x in X for y, v in enumerate(P[x]) if v > 0)


def example(b, w, n):
    """The laws and the relation in the proof of Theorem 2 with h = w/2."""
    h, R = w / 2, 1 - b
    mu = [b - w] + [w / n] * n + [R]
    nu = [b - w + h] + [w / n] * n + [R - h]
    allowed = {(0, 0)} | {(i, 0) for i in range(1, n + 1)} | {(i, i) for i in range(1, n + 1)} | {(n + 1, y) for y in range(n + 2)}
    return mu, nu, {(x, y) for x in range(n + 2) for y in range(n + 2)} - allowed


def main():
    rng = random.Random(28)
    tested, worst = 0, 0
    while tested < 400:
        mu, nu = law(rng, rng.randint(2, 7)), law(rng, rng.randint(2, 7))
        density = rng.uniform(.2, .8)
        F = {(x, y) for x in range(len(mu)) for y in range(len(nu)) if rng.random() < density}
        r, s, e = quantities(mu, nu, F)
        b = max(r + s + [.5])
        if not F or (b > .5 and e > b * (1 - b)):
            continue
        for t in (.5, .9, .99):
            M, f = coupling(mu, nu, F, t)
            for x, row in enumerate(f):
                assert min(row) >= 0 and abs(sum(q * v for q, v in zip(nu, row)) - 1) < 1e-7
            for y in range(len(nu)):
                assert abs(sum(p * f[x][y] for x, p in enumerate(mu)) - 1) < 1e-7
            second = sum(p * q * f[x][y] ** 2 for x, p in enumerate(mu) for y, q in enumerate(nu))
            assert second <= 2 - 1 / M + 1e-7
            assert all(f[x][y] <= (1 - t) * (1 + 2 / (1 - b)) + 1e-9 for x, y in F)
            worst = max(worst, second)
        tested += 1
    print("random relations:", tested, " largest second moment:", round(worst, 4))
    for b, w in ((.6, .1), (.75, .2)):
        for n in (4, 16, 48):
            mu, nu, F = example(b, w, n)
            r, s, e = quantities(mu, nu, F)
            assert max(r + s) <= b + 1e-12 and abs(e - (b * (1 - b) + b * w / 2 - w * w / n)) < 1e-12
            low = w / 2 * log2(n / w ** 2) - 1
            info = least_information(mu, nu, F, 800)
            assert info >= low - 1e-9
            print(f"b = {b}, w = {w}, n = {n}: area {e:.4f}, information {info:.3f}, lower bound {low:.3f}")
    print("all tests passed")


if __name__ == "__main__":
    main()
