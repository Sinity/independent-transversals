"""Checks for Appendix A. Theorem A.4: flat weights on random forests with strengths (floating point).
Theorem A.5: the game on random systems of three rows (exact)."""
import random, math
from itertools import product, permutations
from fractions import Fraction as Q

rng = random.Random(7)


def system(n, links, k, num):
    m = []
    for _ in range(n):
        r = [rng.randint(1, 6) for _ in range(k)]
        m.append([num(2 * v) / sum(r) for v in r])
    c = {}
    for i, j in links:
        for a in range(k):
            for b in range(k):
                c[i, a, j, b] = rng.choice((num(0), num(1), num(rng.randint(1, 9)) / 10))
    def load(i, a):
        return sum(v * (m[j][b] if (p, x) == (i, a) else m[p][x] if (j, b) == (i, a) else 0) for (p, x, j, b), v in c.items())
    ld = {(i, a): load(i, a) for i in range(n) for a in range(k)}
    for key in c:
        i, a, j, b = key
        c[key] /= max(1, ld[i, a], ld[j, b])
    # raise strengths greedily towards load 1
    keys = list(c); rng.shuffle(keys)
    for key in keys:
        i, a, j, b = key
        room = min(1 - c[key], (1 - load(i, a)) / m[j][b], (1 - load(j, b)) / m[i][a])
        c[key] += max(room, 0)
    s = {}
    for (i, a, j, b), v in c.items():
        s[i, a, j, b] = s[j, b, i, a] = v
    return m, s


def law(n, m, s, w, z, skip=None):
    out = {}
    for X in product(*[range(-1, len(m[i])) if i != skip else (-1,) for i in range(n)]):
        p = 1.0
        for i, a in enumerate(X):
            if i != skip:
                p *= z[i] if a < 0 else m[i][a] * w[i][a]
        for i in range(n):
            for j in range(i):
                if X[i] >= 0 and X[j] >= 0:
                    p *= 1 - s.get((i, X[i], j, X[j]), 0)
        out[X] = p
    t = sum(out.values())
    return {X: p / t for X, p in out.items()}, t


worst_phi, worst_psi, worst_bound, fits = 9, 9, 9, 0
for trial in range(120):
    n = rng.choice((2, 3, 4))
    links = [(i, rng.randrange(i)) for i in range(1, n) if rng.random() < .9]
    m, s = system(n, links, 3, float)
    z = [10 ** rng.uniform(-2, 1) for _ in range(n)]
    w = [[1.0] * 3 for _ in range(n)]
    for it in range(6000):  # damped scaling to a flat law
        P, t = law(n, m, s, w, z)
        err = 0
        for i in range(n):
            pi = sum(p for X, p in P.items() if X[i] < 0)
            for a in range(3):
                q = sum(p for X, p in P.items() if X[i] == a) / ((1 - pi) * m[i][a] / 2)
                err = max(err, abs(q - 1)); w[i][a] /= q ** .5
            g = math.exp(sum(m[i][a] / 2 * math.log(w[i][a]) for a in range(3)))
            w[i] = [v / g for v in w[i]]
        if err < 1e-9:
            break
    else:
        continue
    fits += 1
    P, t = law(n, m, s, w, z)
    pis = [sum(p for X, p in P.items() if X[i] < 0) for i in range(n)]
    lam = [(2 + v + math.sqrt(v * v + 4 * v)) / 2 for v in z]
    worst_bound = min(worst_bound, math.log(t) - sum(map(math.log, lam)))
    nb = {i: {j for l in links if i in l for j in l if j != i} for i in range(n)}
    for i in range(n):
        R, _ = law(n, m, s, w, z, skip=i)
        h = lambda a, X: math.prod(1 - s.get((i, a, j, X[j]), 0) for j in range(n) if j != i and X[j] >= 0)
        for a in range(3):
            phi = sum(p * h(a, X) for X, p in R.items())
            psi = sum(p * h(a, X) for X, p in P.items() if X[i] >= 0) / (1 - pis[i])
            worst_psi = min(worst_psi, (1 + phi) / 2 - psi)
            if all(pis[j] >= pis[i] for j in nb[i]):
                worst_phi = min(worst_phi, phi - 2 * pis[i] / (1 + pis[i]))
print(f"A.4: {fits} of 120 fits; least phi - 2pi/(1+pi): {worst_phi:.6f}; least (1+phi)/2 - Psi: {worst_psi:.6f}; least log(Z/bound): {worst_bound:.6f}")
assert fits > 60 and min(worst_phi, worst_psi, worst_bound) > -1e-6


def game(order, m, s, R):
    if not order:
        return Q(1)
    t, rest = order[0], order[1:]
    vals = []
    for x, mass in enumerate(m[t]):
        R2 = {q: R[q] + sum(m[q][b] * s.get((t, x, q, b), 0) for b in range(len(m[q]))) for q in rest}
        vals.append((game(rest, m, s, R2), mass))
    left, tot = R[t], Q(0)  # the opponent removes the labels of largest value first
    for v, mass in sorted(vals, reverse=True):
        r = min(left, mass); left -= r; tot += (mass - r) * v
    return tot


least, slack = Q(99), Q(99)
for trial in range(1500):
    m, s = system(3, [(0, 1), (0, 2), (1, 2)], rng.choice((2, 3)), Q)
    K = sum(m[i][a] * m[j][b] * v for (i, a, j, b), v in s.items()) / 2
    for o in permutations(range(3)):
        D = game(o, m, s, {q: Q(0) for q in range(3)})
        least, slack = min(least, D), min(slack, D - (8 - 2 * K))
print("A.5: least D", float(least), " least D - (8 - 2 sum K)", float(slack))
assert least >= 2 and slack >= 0
ring_m = [[Q(1), Q(1)]] * 3
ring_s = {}
for i in range(3):
    ring_s[i, 0, (i + 1) % 3, 1] = ring_s[(i + 1) % 3, 1, i, 0] = Q(1)
print("ring:", [str(game(o, ring_m, ring_s, {q: Q(0) for q in range(3)})) for o in permutations(range(3))])
