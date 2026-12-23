"""Exact test of inequality H2 (Left to Solve PR #330665) one power of t at a time.

For a transversal f (one label per row, conflicts allowed) let c_i(y) be the number
of chosen labels in other rows adjacent to label y of row i, and K(f) = sum_i c_i(f_i).
Termwise H2 at level k:  d k (k-1) #{f : K(f) = k}
                         <= (n-1) sum_{K(f)=k} sum_i sum_y max(0, c_i(f_i) - c_i(y))^2.
The inequality is from the reduction of Cameron-Lyons (Left to Solve, note 2918993); their note
2919008 has the failure of this termwise version for two rings of three rows at d = 1.
H2 itself is false, see computations/weighted-switches.
Usage: python3 -I h2_termwise.py     (prints failures per degree; observation only)
"""
import itertools
import random


def rand_graph(n, d, tries):
    V = [(i, a) for i in range(n) for a in range(2*d)]
    deg = {v: 0 for v in V}
    E = set()
    for _ in range(tries):
        u, v = random.sample(V, 2)
        if u[0] == v[0] or deg[u] >= d or deg[v] >= d or (u, v) in E or (v, u) in E:
            continue
        E.add((u, v))
        deg[u] += 1
        deg[v] += 1
    return E


def gaps(n, d, E):
    adj = {}
    for u, v in E:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    L, R = {}, {}
    for f in itertools.product(range(2*d), repeat=n):
        c = [[sum(1 for w in adj.get((i, y), ()) if f[w[0]] == w[1]) for y in range(2*d)]
             for i in range(n)]
        K = sum(c[i][f[i]] for i in range(n))
        Q = sum(max(0, c[i][f[i]] - c[i][y])**2 for i in range(n) for y in range(2*d))
        L[K] = L.get(K, 0) + d*K*(K-1)
        R[K] = R.get(K, 0) + (n-1)*Q
    return {k: R.get(k, 0) - L.get(k, 0) for k in sorted(set(L) | set(R))}


def main():
    random.seed(7)
    for d, ns, reps in ((1, (3, 4, 5, 6, 7), 80), (2, (3, 4, 5, 6, 7), 40),
                        (3, (3, 4, 5), 40), (4, (3, 4), 15)):
        bad = total = 0
        for n in ns:
            for _ in range(reps):
                g = gaps(n, d, rand_graph(n, d, random.choice([10, 40, 200, 2000])))
                total += 1
                bad += any(v < 0 for v in g.values())
        print('d', d, 'graphs', total, 'termwise failures', bad, flush=True)


if __name__ == '__main__':
    main()
