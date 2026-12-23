"""Checks four_rows_short_certificate.json: P(no conflict) >= 3/32 for four rows, with a single slack term.

Claim, for EVERY weighted conflict graph on four rows of mass 1, means over the 24 orders of the rows:
  P - 3/32 = c E[1(x ~ y, x' ~ y) (1 - m(N(x) u N(y)))]          x, x' in one row, y in another, c = 13/2
             + sum of E[1(root pattern) f^T Y f]                 three families, Y positive definite
             + sum of c_H P(H)                                   H gives some conflicts and non-conflicts of at most five labels, c_H > 0
Both sides are expanded into products of conflict indicators. After averaging over the orders of the rows such a product
depends only on its graph without isolated labels, with the partition of the labels into rows. Equal coefficients prove
the identity. Exact arithmetic, standard library only.
This is inequality (3.3) of the paper.
For the case of equality let D(x) = sum of (m_j(x) - 1/4)^2 over the three rows j without x. In the first family D is the
second function minus half the first. The first matrix stays positive definite without 64/66825 D^2, so this square may be
added to the right side of (3.3).
Usage: python3 four_rows_short_check.py four_rows_short_certificate.json
"""
import itertools as I, json, sys
from fractions import Fraction as F
cert = json.load(open(sys.argv[1]))

memo = {}
def canon(rows, edges):
    """least form of the graph `edges` without isolated labels, over all orders of the labels"""
    used = sorted({i for e in edges for i in e}); key = (tuple(rows[i] for i in used), frozenset(tuple(used.index(i) for i in e) for e in edges))
    if key not in memo:
        r, E = key; k = len(r); best = None
        for p in I.permutations(range(k)):
            names = {}; rr = tuple(names.setdefault(r[i], len(names)) for i in p); q = {i: a for a, i in enumerate(p)}
            z = (rr, tuple(sorted(tuple(sorted((q[i], q[j]))) for i, j in E)))
            if best is None or z < best: best = z
        memo[key] = best
    return memo[key]

total = {}
def add(rows, yes, no, c):
    """adds c * E[prod of (conflict) over yes * prod of (1 - conflict) over no]"""
    yes = {tuple(sorted(e)) for e in yes}; no = {tuple(sorted(e)) for e in no}
    if any(rows[i] == rows[j] for i, j in yes) or yes & no: return     # labels of one row are never in conflict
    no = [e for e in no if rows[e[0]] != rows[e[1]]]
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

add((0, 1, 2, 3), [], I.combinations(range(4), 2), F(1)); add((), [], [], -F(cert['bound']))        # P - 3/32
s = cert['slack']; c = -F(s['coefficient']); assert c < 0 and s['pair'] in s['conflicts']; x, y = s['pair']; z = len(s['rows'])
add(s['rows'], s['conflicts'], [], c)
for j in range(4):                                                      # 1(z ~ x or z ~ y) = zx + zy - zx zy
    for new, sign in (([(x, z)], -1), ([(y, z)], -1), ([(x, z), (y, z)], 1)):
        add(s['rows']+[j], s['conflicts']+new, [], c*sign)
for q in cert['squares']:
    Y = [[F(a) for a in r] for r in q['Y']]; assert definite(Y); t = len(q['rows'])
    fs = [[(F(a), new, [tuple(e) for e in E]) for a, new, E in f['terms']] for f in q['functions']]; assert len(fs) == len(Y)
    for f, r in zip(fs, Y):
        for g, w in zip(fs, r):
            for (a, n1, E1), (b, n2, E2) in I.product(f, g) if w else ():
                sh = lambda i: i if i < t else i+len(n1)                 # the labels of the second factor are new ones
                add(q['rows']+n1+n2, q['conflicts']+E1+[(sh(i), sh(j)) for i, j in E2], q['free_of_conflict'], -w*a*b)
q = cert['squares'][0]; first, second = ({(tuple(n), tuple(map(tuple, E))): F(a) for a, n, E in f['terms']} for f in q['functions'][:2])
assert first == {((j,), ((0, 1),)): 1 for j in (1, 2, 3)} | {((), ()): F(-3, 4)}                       # m_1 + m_2 + m_3 - 3/4
assert second == {((j, j), ((0, 1), (0, 2))): 1 for j in (1, 2, 3)} | {((), ()): F(-3, 16)}           # m_1^2 + m_2^2 + m_3^2 - 3/16
D = [F(-1, 2), F(1)]+[F(0)]*(len(q['functions'])-2); assert q['rows'] == [0]
assert definite([[F(a)-F(64, 66825)*u*w for a, w in zip(r, D)] for r, u in zip(q['Y'], D)])
for h in cert['densities']:
    assert F(h['coefficient']) > 0; E = h['conflicts']; N = h['free_of_conflict']
    add(h['rows'], E, N, -F(h['coefficient']))
bad = {g: c for g, c in total.items() if c}
print('functions per family', [len(q['functions']) for q in cert['squares']], ' density terms', len(cert['densities']),
      ' products of conflicts', len(total), ' that differ', len(bad))
print('PROVED: P >= 3/32 under the union condition; equality only with conflicts of weight 1/4 in each other row' if not bad else 'NOT an identity')
