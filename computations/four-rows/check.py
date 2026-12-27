"""Exact checks for the four-row stability bound. Standard library only.

1. Lemma 2.1 for all 64 graphs on four labels in different rows.
2. All numbered inequalities of the proof on random systems, in rational arithmetic.
3. Example 1.3 for six values of t. All quantities are polynomials in t of degree at most 4.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import random

PAIRS = list(combinations(range(4), 2))

def connected(edges):
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for a, b in edges:
            for u, v in ((a, b), (b, a)):
                if u == x and v not in seen:
                    seen.add(v); todo.append(v)
    return len(seen) == 4

def graphs():
    for mask in range(64):
        g = [e for i, e in enumerate(PAIRS) if mask >> i & 1]
        subsets = [[e for i, e in enumerate(g) if m >> i & 1] for m in range(1 << len(g))]
        good = [s for s in subsets if connected(s)]
        signed = sum((-1) ** len(s) for s in good)
        trees = sum(len(s) == 3 for s in good)
        adj = lambda x, y: (min(x, y), max(x, y)) in g
        v = pq = 0
        for x, y in g:
            k, l = [z for z in range(4) if z not in (x, y)]
            p, q = adj(x, k) and adj(y, k), adj(x, l) and adj(y, l)
            v += p * (adj(x, l) + adj(y, l)) + q * (adj(x, k) + adj(y, k))
            pq += p and q
        assert -signed <= trees - Q(v, 2) + Q(pq, 3)
    print("Lemma 2.1: 64 graphs")

def system(mass, edges):
    """mass[v], row v // k with four rows of k labels; all quantities of the paper."""
    k = len(mass) // 4
    row = [v // k for v in range(4 * k)]
    adj = [[False] * (4 * k) for _ in range(4 * k)]
    for u, v in edges:
        adj[u][v] = adj[v][u] = True
    load = [[sum((mass[u] for u in range(j * k, j * k + k) if adj[v][u]), Q(0)) for j in range(4)] for v in range(4 * k)]
    assert all(sum(mass[i * k:i * k + k]) == 2 for i in range(4)) and all(sum(l) <= 1 for l in load)
    rows = [range(i * k, i * k + k) for i in range(4)]
    F = sum((mass[a] * mass[b] * mass[c] * mass[d] for a, b, c, d in product(*rows)
             if not (adj[a][b] or adj[a][c] or adj[a][d] or adj[b][c] or adj[b][d] or adj[c][d])), Q(0))
    e = {(i, j): sum((mass[v] * load[v][j] for v in rows[i]), Q(0)) for i, j in PAIRS}
    E = sum(e.values()); Delta = 4 - E
    M = e[0, 1] * e[2, 3] + e[0, 2] * e[1, 3] + e[0, 3] * e[1, 2]
    W = sum((mass[v] * load[v][i] * load[v][j] for v in range(4 * k) for i, j in PAIRS), Q(0))
    A = sum((mass[v] * load[v][i] * load[v][j] * load[v][h] for v in range(4 * k)
             for i, j, h in combinations([j for j in range(4) if j != row[v]], 3)), Q(0))
    T3 = D2 = H = QQ = local = UV = Q(0)
    for u, v in combinations(range(4 * k), 2):
        if not adj[u][v]:
            continue
        w = mass[u] * mass[v]
        i, j = [z for z in range(4) if z not in (row[u], row[v])]
        a, b, c, d = load[u][i], load[u][j], load[v][i], load[v][j]
        p, q = (sum((mass[x] for x in rows[z] if adj[u][x] and adj[v][x]), Q(0)) for z in (i, j))
        f, g = 1 - sum(load[u]), 1 - sum(load[v])
        r, s, y = a + c, b + d, a + c - b - d
        U, V = p * r + q * s, p * s + q * r
        T3 += w * (p + q); D2 += w * (f + g) * (p + q); H += w * (a * d + b * c); QQ += w * (a + b) * (c + d)
        term = y * y / 4 + Q(5, 12) * (a * b + c * d) + V / 2 - p * q / 3
        assert term >= Q(5, 12) * (U + V / 2)
        local += w * term; UV += w * (U + V / 2)
    T, D = T3 / 3, D2 / 2
    C = W - T
    c4 = F - (16 - 4 * E + M + 2 * C)
    B = 6 - 2 * E + M
    assert UV == 3 * T - D and 3 * T <= W and 2 * H <= W - 3 * A and -c4 <= H + A
    if Delta <= 1:
        assert B + W - QQ / 2 >= D + Delta * (1 - Delta) / 2
        assert B + Q(3, 2) * C + c4 >= B + W - QQ / 2 + W / 4 - Q(3, 2) * T + local
    assert F >= 2 + 2 * Delta + Q(3, 4) * C and Q(3, 4) * C >= W / 2
    return F, Delta, C

def random_system(rng):
    k = rng.choice((2, 3, 4))
    mass = []
    for _ in range(4):
        w = [rng.randint(1, 5) for _ in range(k)]
        mass += [Q(2 * x, sum(w)) for x in w]
    free = [Q(1)] * (4 * k); edges = []
    pairs = [(u, v) for u, v in combinations(range(4 * k), 2) if u // k != v // k]
    rng.shuffle(pairs)
    for u, v in pairs:
        if mass[v] <= free[u] and mass[u] <= free[v] and rng.random() < 0.9:
            free[u] -= mass[v]; free[v] -= mass[u]; edges.append((u, v))
    return mass, edges

def cycle_family(t):
    """Rows 0, 1, 0, 1, 2, 3, 2, 3 on a cycle of labels with masses t, t, 1 - t, 1 - t, twice, and two
    complete blocks of mass one between the rows 0, 2 and the rows 1, 3."""
    rows, w = (0, 1, 0, 1, 2, 3, 2, 3), (t, t, 1 - t, 1 - t) * 2
    label, mass = {}, [Q(0)] * 12
    for i in range(8):
        slot = 3 * rows[i] + sum(rows[h] == rows[i] for h in range(i))
        label[i] = slot; mass[slot] = w[i]
    for r in range(4):
        mass[3 * r + 2] = 2 - mass[3 * r] - mass[3 * r + 1]
    edges = [(label[i], label[(i + 1) % 8]) for i in range(8)] + [(2, 8), (5, 11)]
    return mass, edges

if __name__ == "__main__":
    graphs()
    rng = random.Random(4)
    small = 0
    for _ in range(1500):
        F, Delta, C = system(*random_system(rng)); small += Delta <= 1
    print("1500 random systems,", small, "with E >= 3: all steps hold")
    for t in (Q(1, 2), Q(1, 3), Q(1, 4), Q(1, 5), Q(1, 10), Q(1, 100)):
        F, Delta, C = system(*cycle_family(t))
        assert Delta == 0 and C == F - 2 == 2 * t * (1 - t)
    print("Example 1.3: six values of t")
