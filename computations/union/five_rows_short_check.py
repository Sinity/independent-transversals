"""Checks five_rows_short_certificate.json: inequality (3.2) of the paper for five rows.

Claim, for EVERY weighted conflict graph on five rows of mass 1, means over the orders of the rows:
  P - 24/625 = c E[1(x ~ y, x' ~ y) (1 - m(N(x) u N(y)))]     x, x' in one row, y in another, c = 154/25
             + sum of E[1(root pattern) f^T Y f]              four families, Y positive definite
             + sum of c_H P(H)                                H gives some conflicts and non-conflicts of six labels, c_H > 0
In the first family the root is two labels x, x' of one row. Let D(x) = sum of (m_j(x) - 1/5)^2 over the four rows j without x.
D(x) + D(x') is a combination of the functions of this family, and the matrix stays positive definite without
32768/256111875 (D(x) + D(x'))^2. As (D(x) + D(x'))^2 >= D(x)^2 + D(x')^2, one may add 65536/256111875 E[D(x)^2] on the right.
Both sides are expanded into products of conflict indicators. After averaging over the orders of the rows such a product
depends only on its graph without isolated labels, with the partition of the labels into rows. Equal coefficients prove
the identity. Exact arithmetic, standard library only.
In the file all numbers are integers, to be divided by `scale`; a form is a lower triangle, with doubled entries off the diagonal.
Usage: python3 five_rows_short_check.py five_rows_short_certificate.json
"""
import itertools as I, json, sys
from fractions import Fraction as F
cert = json.load(open(sys.argv[1])); scale = cert['scale']
assert cert['bound'] == '24/625' and F(cert['slack'], scale) == F(154, 25)

memo = {}
def canon(rows, edges):
    """a form of the graph `edges` without isolated labels that does not depend on the names of labels and rows"""
    used = sorted({i for e in edges for i in e}); at = {i: a for a, i in enumerate(used)}
    key = (tuple(rows[i] for i in used), frozenset((at[i], at[j]) if at[i] < at[j] else (at[j], at[i]) for i, j in edges))
    if key not in memo:
        r, E = key; k = len(r); nb = [[j for e in E if i in e for j in e if j != i] for i in range(k)]
        kind = [(len(nb[i]), r.count(r[i])) for i in range(k)]                    # invariants of a label, then with its neighbours and its row
        kind = [(kind[i], tuple(sorted(kind[j] for j in nb[i])), tuple(sorted(kind[j] for j in range(k) if r[j] == r[i]))) for i in range(k)]
        groups = [[i for i in range(k) if kind[i] == t] for t in sorted(set(kind))]; best = None
        for parts in I.product(*map(I.permutations, groups)):
            p = [i for part in parts for i in part]; names = {}; rr = tuple(names.setdefault(r[i], len(names)) for i in p)
            q = {i: a for a, i in enumerate(p)}; z = (rr, tuple(sorted(tuple(sorted((q[i], q[j]))) for i, j in E)))
            if best is None or z < best: best = z
        memo[key] = best
    return memo[key]

total = {}
def add(rows, yes, no, c):
    """adds c * E[prod of (conflict) over yes * prod of (1 - conflict) over no]"""
    yes = {tuple(sorted(e)) for e in yes}; no = {tuple(sorted(e)) for e in no}
    if any(rows[i] == rows[j] for i, j in yes) or yes & no: return     # labels of one row are never in conflict
    no = [e for e in no if rows[e[0]] != rows[e[1]]]; assert len(rows) <= 6
    for k in range(len(no)+1):
        for s in I.combinations(no, k):
            g = canon(rows, yes | set(s)); total[g] = total.get(g, 0)+(-1)**k*c

def definite(M):
    M = [r[:] for r in M]; n = len(M); assert all(M[i][j] == M[j][i] for i in range(n) for j in range(n))
    for c in range(n):
        if M[c][c] <= 0: return False
        for i in range(c+1, n):
            f = M[i][c]/M[c][c]; M[i] = [a-f*b for a, b in zip(M[i], M[c])]
    return True

add((0, 1, 2, 3, 4), [], I.combinations(range(5), 2), scale); add((), [], [], -scale*24//625); assert scale % 625 == 0      # P - 24/625
rows, both = [0, 0, 1], [(0, 2), (1, 2)]                                 # x, x', y
add(rows, both, [], -cert['slack'])
for j in range(5):                                                       # 1(z ~ x or z ~ y) = zx + zy - zx zy
    for new, sign in (([(0, 3)], 1), ([(2, 3)], 1), ([(0, 3), (2, 3)], -1)):
        add(rows+[j], both+new, [], sign*cert['slack'])
for q in cert['squares']:
    Y = [[F(q['form'][max(i, j)][min(i, j)], 1 if i == j else 2) for j in range(len(q['form']))] for i in range(len(q['form']))]
    assert definite(Y); t = len(q['rows']); fs = [[(a, n, [tuple(e) for e in E]) for a, n, E in f] for f in q['functions']]; assert len(fs) == len(Y)
    for i, f in enumerate(fs):
        for g, w in zip(fs[:i+1], q['form'][i]):
            for (a, n1, E1), (b, n2, E2) in I.product(f, g) if w else ():
                sh = lambda i: i if i < t else i+len(n1)                 # the labels of the second factor are new ones
                add(q['rows']+n1+n2, q['conflicts']+E1+[(sh(i), sh(j)) for i, j in E2], q['free_of_conflict'], -w*a*b)
for c, rows, yes, no in cert['densities']:
    assert c > 0; add(rows, yes, no, -c)

# D(x) + D(x') in the first family
q = cert['squares'][0]; assert q['rows'] == [0, 0] and not q['conflicts'] and not q['free_of_conflict']
def vector(f):
    """the function f, up to the order of the further labels"""
    d = {}
    for a, n, E in f:
        names = []
        for p in I.permutations(range(len(n))):
            to = [0, 1]+[2+p.index(i) for i in range(len(n))]
            names.append((tuple(n[i] for i in p), tuple(sorted(tuple(sorted((to[i], to[j]))) for i, j in E))))
        d[min(names)] = d.get(min(names), 0)+a
    return {k: a for k, a in d.items() if a}
want = vector([(1, [j, j], [(x, 2), (x, 3)]) for x in (0, 1) for j in (1, 2, 3, 4)]+[(F(-2, 5), [j], [(x, 2)]) for x in (0, 1) for j in (1, 2, 3, 4)]+[(F(8, 25), [], [])])
vs = [vector(f) for f in q['functions']]; keys = sorted({k for v in vs+[want] for k in v}, key=repr); n = len(vs)
A = [[F(v.get(k, 0)) for v in vs]+[F(want.get(k, 0))] for k in keys]; piv = []
for c in range(n):                                                       # solve sum u_k f_k = D(x) + D(x')
    p = next((r for r in range(len(piv), len(A)) if A[r][c]), None)
    if p is None: continue
    r = len(piv); A[r], A[p] = A[p], A[r]; A[r] = [x/A[r][c] for x in A[r]]; piv.append(c)
    for s in range(len(A)):
        if s != r and A[s][c]: A[s] = [x-A[s][c]*y for x, y in zip(A[s], A[r])]
assert not any(r[n] for r in A[len(piv):]); u = [F(0)]*n
for r, c in enumerate(piv): u[c] = A[r][n]
eps = F(32768, 256111875)*scale; Y = [[F(q['form'][max(i, j)][min(i, j)], 1 if i == j else 2) for j in range(n)] for i in range(n)]
assert definite([[Y[i][j]-eps*u[i]*u[j] for j in range(n)] for i in range(n)])

bad = {g: c for g, c in total.items() if c}
print('functions per family', [len(q['functions']) for q in cert['squares']], ' density terms', len(cert['densities']),
      ' products of conflicts', len(total), ' that differ', len(bad))
print('PROVED: P >= 24/625 under the union condition; equality only with conflicts of weight 1/5 in each other row' if not bad else 'NOT an identity')
