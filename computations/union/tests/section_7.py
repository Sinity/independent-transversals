"""Tests of Section 7, in floating point.
1. Theorem 7.1, Steps 1 and 2: at the minimum in the box, the vertex x with P(x in S) <= q(x) and both inequalities of Step 2.
2. Theorem 7.1: random graphs with weights q of total n and q(N[x]) <= 1; the least value over all w of
   log i_n(w) - sum_x q(x) log(w(x)/q(x)) must be >= 0.
3. Inequality (7.1): the least eigenvalue of 1 - m + T and of 1 - m - T for two rows must be >= 0.
4. Theorem 7.2: the density of the proof for epsilon = 1e-7: the least z, the error of the marginals and the largest E rho^2 (< 2).
Usage: python3 section_7.py   (NumPy and SciPy, about a minute)
"""
import numpy as np, itertools as I, math
from scipy.optimize import linprog, minimize
rng = np.random.default_rng(1)

def point(rows, V, Aeq, beq, k=3):
    out = []
    for _ in range(k):
        r = linprog(rng.normal(size=V), A_ub=rows, b_ub=np.ones(len(rows)), A_eq=Aeq, b_eq=beq, method='highs')
        if r.status: return None
        out.append(r.x)
    q = rng.dirichlet(np.ones(k))@np.array(out); q[q < 1e-9] = 0; return q
def light_graph():
    """a random graph with weights q of total n and q(N[x]) <= 1, and its independent sets of n vertices"""
    while True:
        n = int(rng.integers(2, 5)); V = int(rng.integers(n+1, 10)); d = rng.random()*.7
        A = np.triu(rng.random((V, V)) < d, 1); A = A | A.T | np.eye(V, dtype=bool)
        q = point(A.astype(float), V, np.ones((1, V)), [n])
        if q is None: continue
        s = np.flatnonzero(q); A, q = A[np.ix_(s, s)], q[s]
        return n, A, q, independent(A, n)
def independent(A, n):
    S = [t for t in I.combinations(range(len(A)), n) if not any(A[a, b] for a, b in I.combinations(t, 2))]
    M = np.zeros((len(S), len(A))); M[np.arange(len(S))[:, None], np.array(S, dtype=int).reshape(len(S), n)] = 1; return M

worst, count, low, skipped = 9, 0, 0, 0
for _ in range(1500):
    n, A, q, M = light_graph(); u0 = rng.normal(size=len(q))*rng.choice([.3, 1.5]); a = u0.min()   # logarithms of u
    def f(v):
        e = M@(v+np.log(q)); m = e.max(); p = np.exp(e-m); return m+np.log(p.sum())-q@v, p@M/p.sum()-q
    v = minimize(f, u0, jac=True, method='L-BFGS-B', bounds=[(a, z) for z in u0], options=dict(ftol=1e-15, gtol=1e-10)).x
    for _ in range(3000):                                   # projected gradient steps; f is convex
        w = np.clip(v-f(v)[1]*2/n, a, u0)
        if abs(w-v).max() < 1e-9: break
        v = w
    else: skipped += 1; continue
    value, g = f(v); top = np.flatnonzero(v > v.max()-1e-9); low += v.max() > a+1e-6
    # Step 1: P(x in S) <= q(x) for every x with the largest value b > a, and for some x if b = a
    assert (g[top].max() if v.max() > a+1e-6 else g[top].min()) < 1e-5
    x = top[g[top].argmin()]; off = np.where(A[x], 0, q); T = independent(A, n-1)
    # Step 2: u(x) i_(n-1)(v) <= i_n(qu), and the left side is at least u^q
    left = np.exp(v[x])*np.prod(np.where(T > 0, off*np.exp(v), 1), axis=1).sum()
    assert off.sum() >= n-1-1e-9 and left <= np.exp(value+q@v)*(1+1e-4) and left >= np.exp(q@v)*(1-1e-6)
    worst = min(worst, value); count += 1
print('1. minima', count, 'with b > a:', low, 'not converged:', skipped, 'least log(i_n(qu)/u^q):', worst)
assert worst > -1e-7 and count > 1000

worst, count = 9, 0
for _ in range(1500):
    n, A, q, M = light_graph(); lq = M@np.log(q)
    def f(l):
        e = M@l+lq; m = e.max(); p = np.exp(e-m); Z = p.sum(); return m+np.log(Z)-q@l, M.T@(p/Z)-q
    worst = min(worst, minimize(f, np.zeros(len(q)), jac=True, method='BFGS').fun); count += 1
print('2. graphs', count, 'least log i_n(w) - sum q log(w/q):', worst)
assert worst > -1e-7

worst, count = 9, 0
for _ in range(3000):
    k = 4; C = rng.random((k, k)) < rng.random(); A = np.block([[np.zeros((k, k)), C], [C.T, np.zeros((k, k))]])
    rows = np.array([np.maximum(A[x], A[y]) for x in range(k) for y in range(k, 2*k) if A[x, y]] or [np.zeros(2*k)])
    q = point(rows, 2*k, np.kron(np.eye(2), np.ones(k)), [1, 1])
    if q is None: continue
    s = np.flatnonzero(q); w = np.sqrt(q[s]); B = A[np.ix_(s, s)]
    D, T = np.diag(1-B@q[s]), w[:, None]*B*w
    worst = min(worst, np.linalg.eigvalsh(D+T)[0], np.linalg.eigvalsh(D-T)[0]); count += 1
print('3. graphs', count, 'least eigenvalue of 1-m+T and 1-m-T:', worst)
assert worst > -1e-7

least, err, big = 9, 0, 0
for _ in range(2000):
    k = 5; C = rng.random((k, k)) < rng.random(); A = np.block([[np.zeros((k, k)), C], [C.T, np.zeros((k, k))]])
    rows = np.array([np.maximum(A[x], A[y]) for x in range(k) for y in range(k, 2*k) if A[x, y]] or [np.zeros(2*k)])
    q = point(rows, 2*k, np.kron(np.eye(2), np.ones(k)), [1, 1])
    if q is None: continue
    s = np.flatnonzero(q); w = q[s]; one = s < k; B = (1-1e-7)*A[np.ix_(s, s)]
    z = np.linalg.solve(np.diag(1-B@w)-B*w, np.ones(len(s))); a, b = w[one], w[~one]
    rho = (z[one][:, None]+z[~one])/(1+z[one]@a)*(1-B[np.ix_(one, ~one)])
    least = min(least, z.min()); err = max(err, abs(rho@b-1).max(), abs(a@rho-1).max()); big = max(big, a@rho**2@b)
print('4. least z', least, 'marginal error', err, 'largest E rho^2', big)
assert least > -1e-6 and err < 1e-6 and big < 2+1e-6; print('no violation')
