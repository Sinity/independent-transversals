"""Exact check of hd3_certificate.json:  P + e/9 >= 1/3  for three rows under the union condition.
Standard library only; it shares no code with the program that found the certificate.      python3 hd3_check.py

A system: three rows of labels with weights of sum 1 in each row, conflicts between labels of different rows.
m(S) = total weight of a set S of labels (all rows together), N(x) = labels in conflict with x.
Union condition: s(x, y) = 1 - m(N(x) u N(y)) >= 0 for every conflict xy.
P = probability that three labels, one drawn from each row, have no conflict; e = expected number of conflicts.

A configuration (rows, E): k labels drawn independently, label i from row rows[i]; E = set of the pairs in conflict.
Its density is the probability of exactly this pattern, averaged over the 6 ways to name the rows.
The certificate gives four kinds of terms, each >= 0 in every system with the union condition:
  square        c * mean over roots x with pattern T of ( sum_i v_i p_i(x) )^2
                p_i(x) = probability that new labels (rows as in flag i) make pattern i with x and among themselves
  union square  the same with the factor s(x_0, x_1) under the mean, x_0 x_1 the conflict of the root
  slack         c * mean over 4 labels with a given pattern of s(x_a, x_b), ab one of its conflicts
  density       c * density of a configuration of 5 labels
Part A proves  P + e/9 - 1/3 = sum of the terms  for all systems: both sides are linear in the densities of
configurations of 5 labels, and the difference is a combination of the relations
  (density of C with a 5th label from row 0) = (density of C with a 5th label from row j),  C on 4 labels.
Part B computes every term from its definition on random systems (exact fractions) and compares.
Part C is for the case of equality. If P + e/9 = 1/3, every term is 0, and then these linear functions of the
densities of 5 labels are 0: the relations, the densities of the certificate, its slack terms, and for a square
with vector v and every flag j the mean of p_j(x) * sum_i v_i p_i(x) (times s for a union square). Part C shows
that they have rank 94 on the 96 densities, and that the density vectors of the two systems with equality
(three equal classes; the cyclic system) are annihilated and independent. So in every system with equality the
densities of 5 labels are  t * (three classes) + (1 - t) * (cyclic)  for one real t."""
import json, os, sys, random, itertools as I
from fractions import Fraction as Fr
cert = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'hd3_certificate.json')))
ROWPERMS = list(I.permutations(range(3)))
def need(ok):                                        # an explicit test: "assert" would be skipped by python -O
    if not ok: print('RESULT: FAILED (the certificate is not of the stated form: a coefficient <= 0, or a pattern or flag out of place)'); sys.exit(1)

# ---------- Part A ----------
memo = {}
def key(rows, E):
    """least image of a configuration of 5 labels under the 5! orders of the labels and the 3! names of rows"""
    k0 = (tuple(rows), frozenset(E))
    if k0 in memo: return memo[k0]
    best = None; n = len(rows)
    for rp in ROWPERMS:
        r2 = [rp[r] for r in rows]
        for p in I.permutations(range(n)):          # label i goes to place p[i]
            rr = [0]*n
            for i in range(n): rr[p[i]] = r2[i]
            if any(rr[i] > rr[i+1] for i in range(n-1)): continue
            c = (tuple(rr), tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in E)))
            if best is None or c < best: best = c
    memo[k0] = best
    return best
def subsets(pairs):
    for b in I.product((0, 1), repeat=len(pairs)): yield [p for p, x in zip(pairs, b) if x]
def put(f, rows, E, c):
    need(len(rows) == 5 and all(rows[i] != rows[j] for i, j in E))
    k = key(rows, E); f[k] = f.get(k, 0) + c
def extend(rows, E, j):
    """all ways to add one label from row j: (rows, conflicts, labels in conflict with the new one)"""
    k = len(rows)
    for nb in subsets([i for i in range(k) if rows[i] != j]):
        yield tuple(rows)+(j,), set(E) | {(i, k) for i in nb}, set(nb)
def pad(f, rows, E, c):
    if len(rows) == 5: put(f, rows, E, c); return
    for r, F, _ in extend(rows, E, 0): pad(f, r, F, c)
def times_slack(f, rows, E, a, b, c):
    """c * (density of the 4 labels (rows, E)) * s(x_a, x_b), as densities of 5 labels"""
    need(len(rows) == 4 and (min(a, b), max(a, b)) in {tuple(p) for p in E})
    for r, F, _ in extend(rows, E, 0): put(f, r, F, c)
    for j in range(3):
        for r, F, nb in extend(rows, E, j):
            if a in nb or b in nb: put(f, r, F, -c)
def glued(root, T, f1, f2):
    """root labels, then the new labels of flag 1, then those of flag 2; every pattern between the two groups"""
    t = len(root); (a1, F1), (a2, F2) = f1, f2; m = len(a1)
    rows = tuple(root)+tuple(a1)+tuple(a2)
    for i, j in F1: need(i < j and t <= j < t+m)
    for i, j in F2: need(i < j and t <= j < t+len(a2))
    E = {tuple(p) for p in T} | {tuple(p) for p in F1} | {(i if i < t else i+m, j+m) for i, j in F2}
    cross = [(i, j) for i in range(t, t+m) for j in range(t+m, len(rows)) if rows[i] != rows[j]]
    for S in subsets(cross): yield rows, E | set(S)
rhs = {}; count = dict(square=0, union=0, slack=0, density=0)
for blk in cert['squares']:
    root, T, flags = blk['rows'], blk['conflicts'], blk['flags']
    sizes = {len(f[0]) for f in flags}; need(len(sizes) == 1)
    need(len(root)+2*sizes.pop() == (5 if blk['kind'] == 'moment' else 4))
    need(len({(tuple(f[0]), tuple(map(tuple, f[1]))) for f in flags}) == len(flags))
    for c, v in blk['forms']:
        c = Fr(c); v = [Fr(a) for a in v]; need(c > 0 and len(v) == len(flags))
        for i, j in I.product(range(len(v)), repeat=2):
            if v[i] == 0 or v[j] == 0: continue
            for rows, E in glued(root, T, flags[i], flags[j]):
                if blk['kind'] == 'moment': put(rhs, rows, E, c*v[i]*v[j])
                else: times_slack(rhs, rows, E, blk['slack_at'][0], blk['slack_at'][1], c*v[i]*v[j])
        count['square' if blk['kind'] == 'moment' else 'union'] += 1
for t in cert['slack']:
    c = Fr(t['coef']); need(c > 0)
    times_slack(rhs, tuple(t['rows']), {tuple(p) for p in t['conflicts']}, t['slack_at'][0], t['slack_at'][1], c); count['slack'] += 1
for t in cert['densities']:
    c = Fr(t['coef']); need(c > 0)
    put(rhs, tuple(t['rows']), {tuple(p) for p in t['conflicts']}, c); count['density'] += 1
lhs = {}
pad(lhs, (0, 1, 2), set(), Fr(1))                    # P
pad(lhs, (0, 1), {(0, 1)}, Fr(1, 3))                 # e/9 = 3 * (density of one conflict) / 9
put(lhs, (0, 0, 0, 0, 0), set(), Fr(-1, 3))          # five labels from one row: density 1
diff = dict(lhs)
for k, c in rhs.items(): diff[k] = diff.get(k, 0) - c
basis = {}                                           # pivot -> relation with coefficient 1 at the pivot
def reduce(v):
    v = {k: c for k, c in v.items() if c != 0}
    while v:
        k = min(v)
        if k not in basis: return v
        c = v[k]
        for q, d in basis[k].items():
            v[q] = v.get(q, 0) - c*d
            if v[q] == 0: del v[q]
    return v
nrel = 0
for rows in I.combinations_with_replacement(range(3), 4):
    for E in subsets([(i, j) for i in range(4) for j in range(i+1, 4) if rows[i] != rows[j]]):
        for j in (1, 2):
            rel = {}
            for r, F, _ in extend(rows, E, 0): put(rel, r, F, Fr(1))
            for r, F, _ in extend(rows, E, j): put(rel, r, F, Fr(-1))
            rel = reduce(rel); nrel += 1
            if rel:
                k = min(rel); c = rel[k]; basis[k] = {q: d/c for q, d in rel.items()}
left = reduce(diff)
print('A. terms: %(square)d squares, %(union)d union squares, %(slack)d slack terms, %(density)d densities, all with positive coefficients' % count)
print('   configurations of 5 labels met: %d; relations used: %d of rank %d' % (len(set(memo.values())), nrel, len(basis)))
print('   P + e/9 - 1/3 - (sum of the terms), reduced by the relations:', 'ZERO' if not left else 'NOT ZERO  %d coefficients' % len(left))
okA = not left

# ---------- Part B ----------
def evaluate(w, adj):
    """w[r] = list of weights of row r; adj = set of frozensets {(r, a), (r', a')}. Returns P, e, least slack, list of terms."""
    lab = [[(r, a) for a in range(len(w[r]))] for r in range(3)]
    wt = lambda x: w[x[0]][x[1]]
    con = lambda x, y: frozenset((x, y)) in adj
    nb = {x: {y for r in range(3) for y in lab[r] if con(x, y)} for r in range(3) for x in lab[r]}
    mass = lambda S: sum((wt(y) for y in S), Fr(0))
    s = lambda x, y: 1 - mass(nb[x] | nb[y])
    P = sum(wt(x)*wt(y)*wt(z) for x in lab[0] for y in lab[1] for z in lab[2] if not (con(x, y) or con(x, z) or con(y, z)))
    e = sum(wt(x)*wt(y) for a in range(3) for b in range(a+1, 3) for x in lab[a] for y in lab[b] if con(x, y)) + Fr(0)
    least = min([s(x, y) for r in range(3) for x in lab[r] for y in nb[x]] or [Fr(1)])
    terms = []
    for rp in ROWPERMS:                               # row called r in the certificate is row rp[r] of the system
        def tuples(rows): return I.product(*[lab[rp[r]] for r in rows])
        def exact(xs, rows, E, lo=0):                 # pattern E on the pairs with second index >= lo
            return all(con(xs[i], xs[j]) == ((i, j) in E) for j in range(lo, len(xs)) for i in range(j) if rows[i] != rows[j])
        def weight(xs):
            p = Fr(1)
            for x in xs: p *= wt(x)
            return p
        for blk in cert['squares']:
            root, T = tuple(blk['rows']), {tuple(p) for p in blk['conflicts']}; t = len(root)
            fl = [(tuple(f[0]), {tuple(p) for p in f[1]}) for f in blk['flags']]
            forms = [(Fr(c), [Fr(a) for a in v]) for c, v in blk['forms']]; tot = [Fr(0)]*len(forms)
            for xs in tuples(root):
                if not exact(xs, root, T): continue
                p = [sum((weight(ys) for ys in tuples(a) if exact(xs+ys, root+a, F, t)), Fr(0)) for a, F in fl]
                f = weight(xs)*(s(xs[blk['slack_at'][0]], xs[blk['slack_at'][1]]) if blk['kind'] == 'union' else 1)
                for q, (c, v) in enumerate(forms): tot[q] += f*c*sum(a*b for a, b in zip(v, p))**2
            terms += tot
        for tm in cert['slack']:
            rows, E = tuple(tm['rows']), {tuple(p) for p in tm['conflicts']}; a, b = tm['slack_at']
            terms.append(Fr(tm['coef'])*sum((weight(xs)*s(xs[a], xs[b]) for xs in tuples(rows) if exact(xs, rows, E)), Fr(0)))
        for tm in cert['densities']:
            rows, E = tuple(tm['rows']), {tuple(p) for p in tm['conflicts']}
            terms.append(Fr(tm['coef'])*sum((weight(xs) for xs in tuples(rows) if exact(xs, rows, E)), Fr(0)))
    return P, e, least, [x/6 for x in terms]
def classes(parts):                                   # parts[r] = list of (class, weight); conflict = same class
    w = [[Fr(c) for _, c in parts[r]] for r in range(3)]
    adj = {frozenset(((r, a), (q, b))) for r in range(3) for q in range(r+1, 3)
           for a in range(len(parts[r])) for b in range(len(parts[q])) if parts[r][a][0] == parts[q][b][0]}
    return w, adj
g = random.Random(1); cases = []
cases.append(('three equal classes', ) + classes([[(c, Fr(1, 3)) for c in range(3)]]*3))
cases.append(('cyclic, weights 1/2', ) + classes([[(r, Fr(1, 2)), ((r+1) % 3, Fr(1, 2))] for r in range(3)]))
while len(cases) < 22:
    k = [g.randint(1, 3) for _ in range(3)]; D = g.choice([4, 5, 6]); w = []
    for r in range(3):
        c = [1]*k[r]
        for _ in range(D-k[r]): c[g.randrange(k[r])] += 1
        w.append([Fr(a, D) for a in c])
    pairs = [frozenset(((r, a), (q, b))) for r in range(3) for q in range(r+1, 3) for a in range(k[r]) for b in range(k[q])]
    if len(cases) % 2:
        adj = {p for p in pairs if g.random() < g.choice([.2, .5])}
    else:                                             # add conflicts one by one, keep the union condition
        adj = set(); g.shuffle(pairs)
        for p in pairs:
            adj.add(p)
            nbr = lambda x: {y for q in adj if x in q for y in q if y != x}
            if any(sum(w[y[0]][y[1]] for y in nbr(x) | nbr(y0)) > 1 for q in adj for x, y0 in [tuple(q)]): adj.discard(p)
    cases.append(('random %d' % (len(cases)-1), w, adj))
okB = True; nu = 0
for name, w, adj in cases:
    P, e, least, terms = evaluate(w, adj)
    same = P + e/9 - Fr(1, 3) == sum(terms); okB &= same
    if least >= 0: nu += 1; okB &= all(x >= 0 for x in terms)
    print('B. %-20s labels %s  P + e/9 - 1/3 = %-9s sum of terms equal: %s   union condition: %-5s least term %s'
          % (name, [len(x) for x in w], P + e/9 - Fr(1, 3), same, least >= 0, min(terms)))
print('   %d systems, %d of them with the union condition (there every term must be >= 0)' % (len(cases), nu))

# ---------- Part C ----------
allkeys = {key(rows, E) for rows in I.combinations_with_replacement(range(3), 5)
           for E in map(set, subsets([(i, j) for i in range(5) for j in range(i+1, 5) if rows[i] != rows[j]]))}
def absorb(v):
    v = reduce(v)
    if v:
        k = min(v); c = v[k]; basis[k] = {q: d/c for q, d in v.items()}
for t in cert['densities']:
    f = {}; put(f, tuple(t['rows']), {tuple(p) for p in t['conflicts']}, Fr(1)); absorb(f)
for t in cert['slack']:
    f = {}; times_slack(f, tuple(t['rows']), {tuple(p) for p in t['conflicts']}, t['slack_at'][0], t['slack_at'][1], Fr(1)); absorb(f)
for blk in cert['squares']:
    root, T, flags = blk['rows'], blk['conflicts'], blk['flags']
    for c, v in blk['forms']:
        v = [Fr(a) for a in v]
        for j in range(len(v)):
            f = {}
            for i in range(len(v)):
                if v[i] == 0: continue
                for rows, E in glued(root, T, flags[j], flags[i]):
                    if blk['kind'] == 'moment': put(f, rows, E, v[i])
                    else: times_slack(f, rows, E, blk['slack_at'][0], blk['slack_at'][1], v[i])
            absorb(f)
def densities(parts):                                 # exact densities of all configurations of 5 labels
    d = {}
    for rows in I.product(range(3), repeat=5):
        pairs = [(i, j) for i in range(5) for j in range(i+1, 5) if rows[i] != rows[j]]
        for xs in I.product(*[parts[r] for r in rows]):
            p = Fr(1)
            for x in xs: p *= x[1]
            k = (rows, frozenset((i, j) for i, j in pairs if xs[i][0] == xs[j][0])); d[k] = d.get(k, 0) + p
    return {k: sum((d.get((tuple(rp[r] for r in k[0]), frozenset(k[1])), Fr(0)) for rp in ROWPERMS), Fr(0))/6 for k in allkeys}   # mean over the names of the rows
d1 = densities([[(c, Fr(1, 3)) for c in range(3)]]*3)
d2 = densities([[(r, Fr(1, 2)), ((r+1) % 3, Fr(1, 2))] for r in range(3)])
killed = all(sum(c*d.get(k, 0) for k, c in vec.items()) == 0 for d in (d1, d2) for vec in basis.values())
k1 = max(d1, key=lambda k: d1[k]); indep = any(d1[k]*d2.get(k1, 0) != d1[k1]*d2.get(k, 0) for k in d1)
okC = len(allkeys) == 96 and len(basis) == len(allkeys) - 2 and killed and indep
print('C. densities of 5 labels: %d; rank of the functions that vanish at equality: %d; both systems annihilated: %s, independent: %s'
      % (len(allkeys), len(basis), killed, indep))
print('RESULT:', 'certificate verified; equality face = line through the two systems' if okA and okB and okC else 'FAILED')
sys.exit(0 if okA and okB and okC else 1)
