"""Writes the data files of FourRows or FiveRows (exact arithmetic, standard library only).

For n rows, the place 2 * n * s + 2 * r + i is the label number i (0 or 1) of part s (0, 1 or 2) in
row r. Usage, for both certificates in ../computations/union:
python -I scripts/generate.py ../computations/union/four_rows_short_certificate.json FourRows/Data
python -I scripts/generate.py ../computations/union/five_rows_short_certificate.json FiveRows/Data
"""
import itertools as I
import json
import sys
from fractions import Fraction as F
from math import gcd, lcm

cert = json.load(open(sys.argv[1]))
ROWS, NAME = {'3/32': (4, 'FourRows'), '24/625': (5, 'FiveRows')}[cert['bound']]
TOP, BOTTOM = map(int, cert['bound'].split('/'))
PART, PLACES, BITS, W = 2 * ROWS, 6 * ROWS, 5, 12
LIMIT = 6000   # products in one file, about 2 GB for the kernel
row = lambda p: p // 2 % ROWS


def put(rows, part=0):
    """places for labels in the given rows, from the given part on"""
    seen = [0] * ROWS
    out = []
    for r in rows:
        k = seen[r]
        seen[r] += 1
        out.append(PART * (part + k // 2) + 2 * r + k % 2)
    return out


def ldl(Y):
    """natural numbers c, w k and integers l i k with c * Y i j = sum k, w k * l i k * l j k"""
    n = len(Y)
    A = [[F(x) for x in r] for r in Y]
    cols, wts = [], []
    for k in range(n):
        assert A[k][k] > 0
        v = [A[i][k] for i in range(n)]
        m = lcm(*(x.denominator for x in v))
        z = [int(x * m) for x in v]
        g = gcd(*z)
        z = [x // g for x in z]
        w = 1 / A[k][k] * F(g, m)**2
        for i in range(k, n):
            if z[i]:
                for j in range(k, n):
                    A[i][j] -= w * z[i] * z[j]
        cols.append(z)
        wts.append(w)
    assert not any(any(r) for r in A)
    c = lcm(*(w.denominator for w in wts))
    return c, [int(w * c) for w in wts], [[cols[k][i] for k in range(i + 1)] for i in range(n)]


def symmetric(M):
    n = len(M)
    return [[F(M[max(i, j)][min(i, j)], 1 if i == j else 2) for j in range(n)] for i in range(n)]


def solve(vectors, target):
    """rational coefficients x with sum x k * vectors k = target (dictionaries)"""
    keys = sorted({*target, *(k for v in vectors for k in v)}, key=repr)
    n = len(vectors)
    A = [[F(v.get(k, 0)) for v in vectors] + [F(target.get(k, 0))] for k in keys]
    piv = []
    for c in range(n):
        p = next((r for r in range(len(piv), len(A)) if A[r][c]), None)
        if p is None:
            continue
        r = len(piv)
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for q in range(len(A)):
            if q != r and A[q][c]:
                A[q] = [x - A[q][c] * y for x, y in zip(A[q], A[r])]
        piv.append(c)
    assert not any(r[n] for r in A[len(piv):])
    x = [F(0)] * n
    for r, c in enumerate(piv):
        x[c] = A[r][n]
    return x


def integers(cert):
    """the certificate for four rows, which has fractions, in the format of the one for five rows"""
    dens = [(F(h['coefficient']), h['rows'], h['conflicts'], h['free_of_conflict'])
            for h in cert['densities']]
    assert cert['slack']['rows'] == [0, 0, 1]
    slack = F(cert['slack']['coefficient'])
    squares = []
    for q in cert['squares']:
        funs = [[(F(a), new, E) for a, new, E in f['terms']] for f in q['functions']]
        d = lcm(*(a.denominator for f in funs for a, _, _ in f))
        form = [[F(q['Y'][i][j]) * (1 if i == j else 2) / d**2 for j in range(i + 1)]
                for i in range(len(funs))]
        squares.append({**q, 'form': form,
                        'functions': [[(int(a * d), new, E) for a, new, E in f] for f in funs]})
    scale = lcm(BOTTOM, slack.denominator, *(c.denominator for c, *_ in dens),
                *(y.denominator for q in squares for r in q['form'] for y in r))
    for q in squares:
        q['form'] = [[int(scale * y) for y in r] for r in q['form']]
    return {'scale': scale, 'slack': int(scale * slack), 'squares': squares,
            'densities': [(int(scale * c), *h) for c, *h in dens]}


if ROWS == 4:
    cert = integers(cert)
scale, slack = cert['scale'], cert['slack']
assert scale % BOTTOM == 0
blocks = []
for q in cert['squares']:
    root = put(q['rows'])
    assert max(root) < PART
    funs = []
    for f in q['functions']:
        terms = []
        for a, new, E in f:
            at = root + put(new, 1)
            assert max(at) < 2 * PART
            terms.append((a, [(at[i], at[j]) for i, j in E]))
        funs.append(terms)
    pairs = [[(root[i], root[j]) for i, j in q[k]] for k in ('conflicts', 'free_of_conflict')]
    blocks.append([*pairs, funs, q['form']])
dens = []
for c, rows, yes, no in cert['densities']:
    at = put(rows)
    assert c > 0
    dens.append((c, [(at[i], at[j]) for i, j in yes], [(at[i], at[j]) for i, j in no]))

# split off a multiple of the square of the deviation of the conflict masses from 1 / ROWS, summed
# over the root labels of the first form
FIRST = len(cert['squares'][0]['rows'])
mass = [t for p in range(FIRST) for t in (
    *(t for r in range(PART + 2, 2 * PART, 2)
      for t in ((ROWS**2, [(p, r), (p, r + 1)]), (-2 * ROWS, [(p, r)]))), (ROWS - 1, []))]


def vector(f):
    """a function of the root labels and further labels, up to the names of the labels in a row"""
    d = {}
    for a, L in f:
        best = None
        for flips in I.product((0, 1), repeat=ROWS):
            g = lambda x: x ^ flips[row(x)] if x >= PART else x
            k = tuple(sorted(tuple(sorted((g(x), g(y)))) for x, y in L))
            best = k if best is None or k < best else best
        d[best] = d.get(best, 0) + a
    return d


v = solve([vector(f) for f in blocks[0][2]], vector(mass))
m = lcm(*(2 * x.denominator for x in v))


def without(eps):
    M = blocks[0][3]
    n = len(M)
    return [[int(M[i][j] - (1 if i == j else 2) * eps * v[i] * v[j]) for j in range(i + 1)]
            for i in range(n)]


def definite(M):
    try:
        ldl(symmetric(M))
        return True
    except AssertionError:
        return False


eps = m * m
assert definite(without(eps))
while definite(without(4 * eps)):
    eps *= 2
blocks[0][3] = without(eps)
blocks.append([[], [], [mass], [[eps]]])


# the same lists of products as in Rows.Checker
def mul(p, q):
    return [(a * b, L + K) for a, L in p for b, K in q]


def prod(ps):
    out = [(1, [])]
    for p in reversed(ps):
        out = mul(p, out)
    return out


shift = lambda p: [(a, [tuple(x if x < PART else x + PART for x in e) for e in L]) for a, L in p]
free = lambda e: [(1, []), (-1, [e])]
smul = lambda c, p: [(c * a, L) for a, L in p]


def pattern(base, fr):
    return mul([(1, base)], prod([free(e) for e in fr]))


goal = pattern([], [(2 * i, 2 * j) for i, j in I.combinations(range(ROWS), 2)])
slackpoly = mul([(1, [(0, 2), (1, 2)])], [(1, []), (-1, [(2, PART)]), (-1, [(0, PART + 2)])] + [
    t for r in range(PART + 4, 2 * PART, 2)
    for t in ((-1, [(0, r)]), (-1, [(2, r)]), (1, [(0, r), (2, r)]))])
head = [smul(-scale, goal), [(TOP * (scale // BOTTOM), [])], smul(slack, slackpoly)]
parts = []   # name, Lean expression, polynomials
for k, (base, fr, funs, M) in enumerate(blocks):
    rows = [[mul(pattern(base, fr), smul(M[i][j], mul(funs[i], shift(funs[j]))))
             for j in range(i + 1)] for i in range(len(funs))]
    lo = 0
    while lo < len(rows):
        n = 1
        while lo + n < len(rows) and sum(len(p) for r in rows[lo:lo + n + 1] for p in r) <= LIMIT:
            n += 1
        parts.append((k, lo, n, [p for r in rows[lo:lo + n] for p in r]))
        lo += n
polys = [smul(c, pattern(b, f)) for c, b, f in dens]
parts.append(('head', 0, 3, head))
parts.append(('densities', 0, len(polys), polys))

# representatives of the products up to the order of the rows and of the labels in a row, and for
# every product a permutation of the places that maps it to its representative
norm = lambda L: frozenset(tuple(sorted(e)) for e in L)
count = {}
for *_, ps in parts:
    for p in ps:
        for _, L in p:
            k = norm(L)
            count[k] = count.get(k, 0) + 1


def forms(E):
    """all ways to move the labels of E to the first places of the rows: (new pairs, map)"""
    used = sorted({p for e in E for p in e})
    rows = sorted({row(p) for p in used})
    groups = [[p for p in used if row(p) == r] for r in rows]
    for target in I.permutations(range(len(rows))):
        spots = [[p for p in range(PLACES) if row(p) == t][:len(g)] for t, g in zip(target, groups)]
        if [len(s) for _, s in sorted(zip(target, spots))] != sorted(map(len, groups), reverse=True):
            continue
        for orders in I.product(*(I.permutations(s) for s in spots)):
            f = {p: q for g, o in zip(groups, orders) for p, q in zip(g, o)}
            yield tuple(sorted(tuple(sorted((f[i], f[j]))) for i, j in E)), f


def complete(f):
    """a permutation of all places along the rows that extends f"""
    t = {row(p): row(q) for p, q in f.items()}
    rest = [r for r in range(ROWS) if r not in t.values()]
    for r in range(ROWS):
        if r not in t:
            t[r] = rest.pop(0)
    g = dict(f)
    for r in range(ROWS):
        spots = [q for q in range(PLACES) if row(q) == t[r] and q not in f.values()]
        for p in range(PLACES):
            if row(p) == r and p not in g:
                g[p] = spots.pop(0)
    assert sorted(g.values()) == list(range(PLACES))
    return tuple(g[p] for p in range(PLACES))


class Partial:
    """a partial permutation along the rows"""

    def __init__(self):
        self.f, self.inv, self.t, self.tinv = {}, {}, {}, {}

    def fits(self, g):
        for p, q in g.items():
            if self.f.get(p, q) != q or self.inv.get(q, p) != p:
                return False
            a, b = row(p), row(q)
            if self.t.get(a, b) != b or self.tinv.get(b, a) != a:
                return False
        return True

    def add(self, g):
        for p, q in g.items():
            self.f[p], self.inv[q] = q, p
            self.t[row(p)], self.tinv[row(q)] = row(q), row(p)


repcount, choice, perms = {}, {}, []
for E in sorted(count, key=lambda E: (-len({p for e in E for p in e}), -count[E], sorted(E))):
    maps = list(forms(E))
    rep = min(z for z, _ in maps)
    maps = [f for z, f in maps if z == rep]
    repcount[rep] = repcount.get(rep, 0) + count[E]
    j, f = next(((j, f) for j, g in enumerate(perms) for f in maps if g.fits(f)),
                (len(perms), maps[0]))
    if j == len(perms):
        perms.append(Partial())
    perms[j].add(f)
    choice[E] = rep, j
perms = [complete(g.f) for g in perms]
reps = sorted(repcount, key=lambda r: (-repcount[r], r))   # frequent ones first
index = {r: i for i, r in enumerate(reps)}
assert len(reps) <= 1 << W and len(perms) <= 1 << W
total = [0] * len(reps)
for *_, ps in parts:
    for p in ps:
        for a, L in p:
            total[index[choice[norm(L)][0]]] += a
assert not any(total)
size = sum(abs(a) for *_, ps in parts for p in ps for a, _ in p)
digit_bits = size.bit_length()
print('products', sum(count.values()), 'different', len(count), 'representatives', len(reps),
      'permutations', len(perms), 'bits of a digit', digit_bits, 'parts', len(parts))


# output
def seq(items, indent, first):
    """items separated by commas, in lines of at most 100 characters"""
    lines, cur = [], first
    for k, x in enumerate(items):
        x += ',' if k < len(items) - 1 else ']'
        if k and len(cur) + 1 + len(x) > 100:
            lines.append(cur)
            cur = ' ' * indent + x
        else:
            cur += (' ' if k else '') + x
    return '\n'.join(lines + [cur])


num = lambda x: str(x) if abs(x) < 1 << 64 else hex(x)
pairs = lambda L: '[' + ', '.join(f'({i}, {j})' for i, j in L) + ']'
matrix = lambda M: ',\n      '.join(seq([num(x) for x in r], 7, '[') for r in M)


def tree(values):
    """binary tree in which value i is at the end of the path of the binary digits of i"""
    if len(values) <= 1:
        return f'.leaf {hex(values[0]) if values else 0}'
    return f'.node ({tree(values[::2])}) ({tree(values[1::2])})'


def witness(p):
    n = 0
    for _, L in reversed(p):
        r, j = choice[norm(L)]
        n = n << 2 * W | j << W | index[r]
    return hex(n)


code = lambda e: PLACES * min(e) + max(e)
digits = lambda g: sum(q << BITS * p for p, q in enumerate(g))
folder = sys.argv[2]


def write(name, imports, doc, body):
    text = ['module', '', *(f'public import {i}' for i in imports), '',
            '/-! Generated by `scripts/generate.py`. ' + doc,
            'The format is described in `Rows.Checker`. -/', '', 'set_option maxRecDepth 100000', '',
            '@[expose] public noncomputable section', '', 'open Rows', '', f'namespace {NAME}', '', body, '',
            f'end {NAME}', '']
    open(f'{folder}/{name}.lean', 'w').write('\n'.join(text))


write('Frame', ['Rows.Checker'], 'Representatives of the products, and permutations.', f'''\
/-- The representatives of the products. -/
def repsTable : Table :=
  {tree([sum(1 << code(e) for e in r) for r in reps])}

/-- The permutations of the places. -/
def placesTable : Table :=
  {tree([digits(g) for g in perms])}

/-- The inverse permutations. -/
def placesInvTable : Table :=
  {tree([digits([g.index(p) for p in range(PLACES)]) for g in perms])}

/-- The tables for all parts. -/
def frame : Frame {ROWS} where
  reps := repsTable
  numReps := {len(reps)}
  places := placesTable
  placesInv := placesInvTable
  numPerms := {len(perms)}
  digitBits := {digit_bits}

theorem frame_valid : frame.valid = true := by
  decide +kernel''')
for k, (base, fr, funs, M) in enumerate(blocks):
    den, wts, fac = ldl(symmetric(M))
    print('block', k, 'functions', len(funs), 'bits of the denominator', den.bit_length())
    body = ',\n      '.join(seq([f'({a}, {pairs(L)})' for a, L in f], 7, '[') for f in funs)
    if k == len(blocks) - 1:
        body = f'massPoly {ROWS} {FIRST}'
    write(f'Block{k}', ['Rows.Checker'], f'The quadratic form number {k}.', f'''\
/-- The quadratic form number {k}, for {len(funs)} function{'s' * (len(funs) > 1)}. -/
def block{k} : Block {ROWS} where
  base := {pairs(base)}
  avoid := {pairs(fr)}
  funs :=
    [ {body} ]
  form :=
    [ {matrix(M)} ]
  den := {num(den)}
  weights :=
{seq([num(x) for x in wts], 5, '    [')}
  factors :=
    [ {matrix(fac)} ]

theorem block{k}_valid : block{k}.valid = true := by
  decide +kernel''')
body = ',\n    '.join(f'⟨{c}, {pairs(b)}, {pairs(f)}⟩' for c, b, f in dens)
write('Densities', ['Rows.Checker'], 'The probabilities of patterns.', f'''\
/-- `{BOTTOM} / {TOP}` times the constant term. -/
def scale : Nat := {scale}

/-- The coefficient of the slack term. -/
def slack : Nat := {slack}

/-- The nonnegative multiples of probabilities of patterns. -/
def densities : List Density :=
  [ {body} ]''')
for t, (k, lo, n, ps) in enumerate(parts):
    name, expr, imp = ((f'Part{t}', f'(block{k}.rows {lo} {n})', f'Block{k}') if isinstance(k, int)
                       else (f'Part{t}', f'(headTerms {ROWS} {TOP} {BOTTOM} scale slack)' if k == 'head'
                             else '(densities.map Density.poly)', 'Densities'))
    val = [0] * len(reps)
    bound = 0
    for p in ps:
        for a, L in p:
            val[index[choice[norm(L)][0]]] += a
            bound += abs(a)
    value = sum(a << digit_bits * i for i, a in enumerate(val))
    wit = ',\n    '.join(witness(p) for p in ps)
    # every part imports the one before, so that only one at a time is checked
    before = f'{NAME}.Data.Part{t - 1}' if t else f'{NAME}.Data.Frame'
    note = ('One part of the comparison.' if t == 0 else 'One part of the comparison. The import of\n'
            'the part before is not used: it only makes Lake check one part at a time, to save memory.')
    write(name, [before, f'{NAME}.Data.{imp}'], note, f'''\
/-- The numbers of the representatives and permutations in part {t}. -/
def witness{t} : List Nat :=
  [ {wit} ]

/-- The collected coefficients of part {t}. -/
def value{t} : Int := {hex(value)}

theorem part{t} : frame.check {expr} witness{t} value{t} {bound} = true := by
  decide +kernel''')
    print(name, expr, sum(map(len, ps)), 'products, longest', max(map(len, ps)))
