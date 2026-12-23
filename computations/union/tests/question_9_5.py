"""Random tests of Question 9.5 in floating point: the least relative entropy D(mu || q) of a law mu on the independent transversals
that chooses every label v with probability q(v), against log(n^n/n!). Iterative scaling; graphs with slow convergence are skipped.
Usage: python3 question_9_5.py [SECONDS]   (NumPy, 40 seconds by default)"""
import itertools, math, sys, time
import numpy as np

def graph(rows, edges):
    q = np.concatenate([np.array(r, float) / sum(r) for r in rows])
    row = np.repeat(range(len(rows)), [len(r) for r in rows])
    C = np.zeros((len(q), len(q)), bool)
    for a, b in edges: C[a, b] = C[b, a] = True
    return row, q, C

def union(C, q, a, b): return q[C[a] | C[b]].sum()
def feasible(C, q): return all(union(C, q, a, b) <= 1 + 1e-9 for a, b in zip(*np.where(C)))

def loss(row, q, C, it=20000):
    """min D(mu | product law) over laws mu on independent transversals with marginals q; and the marginal error."""
    pos = [x for x in range(len(q)) if q[x] > 0]; T = [()]
    for i in range(row.max() + 1):
        T = [t + (x,) for t in T for x in pos if row[x] == i and not any(C[x, y] for y in t)]
    T = np.array(T); p = q[T].prod(1); r = p.copy(); I = [np.where((T == x).any(1))[0] for x in pos]
    for _ in range(it):
        e = 0
        for x, j in zip(pos, I):
            s = r[j].sum(); e = max(e, abs(s - q[x])); r[j] *= q[x] / s
        if e < 1e-9: break
    k = r > 0
    return (r[k] * np.log(r[k] / p[k])).sum(), e

rng = np.random.default_rng(1); T0 = time.time(); cnt = 0; w = -9.; skipped = 0
while time.time() - T0 < float(sys.argv[1] if len(sys.argv) > 1 else 40):
    n = int(rng.integers(2, 5)); k = int(rng.integers(2, 5 if n < 4 else 4))
    rows = rng.integers(1, 5, (n, k)) if rng.random() < .5 else np.ones((n, k))
    row, q, C = graph(rows, []); E = [(a, b) for a, b in itertools.combinations(range(n*k), 2) if row[a] != row[b]]; rng.shuffle(E)
    for a, b in E:
        C[a, b] = C[b, a] = True
        if not feasible(C, q): C[a, b] = C[b, a] = False
    d, e = loss(row, q, C, 3000)
    if e > 1e-5: skipped += 1; continue
    cnt += 1; w = max(w, d - math.log(n**n / math.factorial(n)))
print("%d graphs (%d skipped, slow convergence); largest value minus bound: %.6f" % (cnt, skipped, w))
assert w < 1e-4; print("no violation")
