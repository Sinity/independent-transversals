"""Tests of the inequality with weights (1.2) on small random graphs. Floating point, needs NumPy.

A graph is good if and only if some law on its independent transversals has uniform marginals and costs at most n - 1 bits
(Lemma 2.1). The law of largest entropy with uniform marginals is computed by scaling one row after another.
This tests statements and proves nothing. Usage: python3 check_weights.py [seed]
"""
import itertools
import random
import sys
import numpy as np


def price(k, n, conflicts):
    """Bits lost by the best law. conflicts: pairs ((i, a), (j, b))."""
    allowed = np.ones((k,) * n, bool)
    for (i, a), (j, b) in conflicts:
        cell = [slice(None)] * n
        cell[i], cell[j] = a, b
        allowed[tuple(cell)] = False
    law = allowed / max(1, allowed.sum())
    for _ in range(3000):
        error = 0.
        for i in range(n):
            axes = tuple(j for j in range(n) if j != i)
            mass = law.sum(axis=axes)
            if mass.min() < 1e-200:
                return float("inf")
            factor = 1 / (k * mass)
            error = max(error, abs(factor - 1).max())
            law = law * factor.reshape([k if j == i else 1 for j in range(n)])
        if error < 1e-9:
            break
    x = law[law > 0]
    return n * np.log2(k) + (x * np.log2(x)).sum()


def random_graph(rng, d, rows, links):
    """Conflicts between the linked pairs of rows, degrees at most d, no more can be added."""
    k, degree, edges = 2 * d, {}, []
    pairs = [((i, a), (j, b)) for i, j in links for a in range(k) for b in range(k)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if degree.get(u, 0) < d and degree.get(v, 0) < d:
            edges.append((u, v))
            degree[u], degree[v] = degree.get(u, 0) + 1, degree.get(v, 0) + 1
    return edges


def dense(d, edges, i, j):
    count = {(r, a): 0 for r in (i, j) for a in range(2 * d)}
    for u, v in edges:
        if {u[0], v[0]} == {i, j}:
            count[u] += 1
            count[v] += 1
    return min(count[i, a] for a in range(2 * d)) + min(count[j, a] for a in range(2 * d)) >= d


def main(seed):
    rng = random.Random(seed)
    worst = {}

    def note(name, value, bound):
        n, top = worst.get(name, (0, -9.))
        worst[name] = n + 1, max(top, value - bound)
        assert value <= bound + 1e-6, (name, value, bound)

    for _ in range(250):                                    # three or four rows, any links
        d, n = rng.choice(((2, 3), (2, 4), (3, 3)))
        edges = random_graph(rng, d, n, list(itertools.combinations(range(n), 2)))
        cost = price(2 * d, n, edges)
        few = n == 3 and any(dense(d, edges, i, j) for i, j in itertools.combinations(range(n), 2))
        note("three rows with a dense link, Theorem 4.2" if few else "no hypothesis (open)", cost, n - 1)
    for _ in range(60):                                     # two graphs with three rows, one common row, load d from each
        d = 2
        one = random_graph(rng, d, 3, [(0, 1), (0, 2), (1, 2)])
        two = random_graph(rng, d, 3, [(0, 1), (0, 2), (1, 2)])
        costs = price(4, 3, one), price(4, 3, two)
        move = {0: 0, 1: 3, 2: 4}
        both = one + [((move[u[0]], u[1]), (move[v[0]], v[1])) for u, v in two]
        note("gluing: union minus the sum of the parts, Proposition 5.1", price(4, 5, both), sum(costs))
    for _ in range(150):                                    # Lemma 6.2: matchings
        rows, columns = rng.choice(((2, 3), (3, 4), (3, 5), (4, 5)))
        p = np.array([[rng.random() ** 3 * (rng.random() < .8) for _ in range(columns)] for _ in range(rows)])
        for _ in range(200):                                # scale to the hypotheses
            p /= np.maximum(p.sum(axis=1, keepdims=True), 1e-12)
            cap = np.where((p > 0).sum(axis=0) > 2, .74, .99)
            p *= np.minimum(1, cap / np.maximum(p.sum(axis=0), 1e-12))
        if abs(p.sum(axis=1) - 1).max() > 1e-9:
            continue
        choices = [c for c in itertools.permutations(range(columns), rows) if all(p[i, c[i]] > 0 for i in range(rows))]
        law = np.ones(len(choices)) / len(choices)
        member = [np.array([[c[i] == j for c in choices] for j in range(columns)]) for i in range(rows)]
        for _ in range(3000):
            error = 0.
            for i in range(rows):
                mass = member[i] @ law
                factor = np.where(p[i] > 0, p[i] / np.maximum(mass, 1e-300), 0)
                error = max(error, abs(mass - p[i]).max())
                law = law * (factor @ member[i])
            if error < 1e-10:
                break
        x, q = law[law > 0], p[p > 0]
        note("matchings, Lemma 6.2", (x * np.log2(x)).sum() - (q * np.log2(q)).sum(), rows - 1)
    for name, (n, top) in worst.items():
        print(f"{name}: {n} cases, largest price minus bound {top:.4f} bits")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
