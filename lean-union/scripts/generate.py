"""Writes FourRows/Data.lean from certificate.json (exact arithmetic, standard library only).

The place 8 * s + 2 * r + i is the label number i (0 or 1) of part s (0, 1 or 2) in row r.
Usage: python -I generate.py CERTIFICATE OUTPUT
"""
import itertools as I
import json
import sys
from fractions import Fraction as F
from math import gcd, lcm

cert = json.load(open(sys.argv[1]))
ROWS, PLACES, BITS = 4, 24, 5
row = lambda p: p // 2 % 4


def put(rows, part=0):
    """places for labels in the given rows, from the given part on"""
    seen = [0] * ROWS
    out = []
    for r in rows:
        k = seen[r]
        seen[r] += 1
        out.append(8 * (part + k // 2) + 2 * r + k % 2)
    return out


# the certificate with places instead of labels, and with integers instead of fractions
blocks = []
for q in cert['squares']:
    root = put(q['rows'])
    assert max(root) < 8
    funs = []
    for f in q['functions']:
        terms = []
        for a, new, E in f['terms']:
            at = root + put(new, 1)
            assert max(at) < 16
            terms.append((F(a), [(at[i], at[j]) for i, j in E]))
        funs.append(terms)
    d = lcm(*(a.denominator for f in funs for a, _ in f))
    funs = [[(int(a * d), L) for a, L in f] for f in funs]
    Y = [[F(a) / d**2 for a in r] for r in q['Y']]
    pairs = [[(root[i], root[j]) for i, j in q[k]] for k in ('conflicts', 'free_of_conflict')]
    blocks.append((*pairs, funs, Y))
dens = []
for h in cert['densities']:
    at = put(h['rows'])
    dens.append((F(h['coefficient']), *([(at[i], at[j]) for i, j in h[k]]
                                        for k in ('conflicts', 'free_of_conflict'))))
slack = F(cert['slack']['coefficient'])
assert cert['slack']['rows'] == [0, 0, 1] and cert['bound'] == '3/32'
scale = lcm(32, slack.denominator, *(c.denominator for c, _, _ in dens),
            *(y.denominator for b in blocks for r in b[3] for y in r))
tri = [[[int(scale * (Y[i][j] if i == j else 2 * Y[i][j])) for j in range(i + 1)]
        for i in range(len(Y))] for *_, Y in blocks]


def ldl(Y):
    """natural numbers c, w k and integers l i k with c * Y i j = sum k, w k * l i k * l j k"""
    n = len(Y)
    A = [r[:] for r in Y]
    cols, wts = [], []
    for k in range(n):
        assert A[k][k] > 0
        v = [A[i][k] for i in range(n)]
        m = lcm(*(x.denominator for x in v))
        z = [int(x * m) for x in v]
        g = gcd(*z)
        z = [x // g for x in z]
        w = 1 / A[k][k] * F(g, m)**2
        A = [[A[i][j] - w * z[i] * z[j] for j in range(n)] for i in range(n)]
        cols.append(z)
        wts.append(w)
    assert not any(any(r) for r in A)
    c = lcm(*(w.denominator for w in wts))
    return c, [int(w * c) for w in wts], [[cols[k][i] for k in range(i + 1)] for i in range(n)]


# split off a multiple of the square of 16 * sum r, (m r - 1/4)^2, m r = conflict mass in row r
mass = [(16, [(0, 10), (0, 11)]), (-8, [(0, 10)]), (16, [(0, 12), (0, 13)]), (-8, [(0, 12)]),
        (16, [(0, 14), (0, 15)]), (-8, [(0, 14)]), (3, [])]
assert [len(f) for f in blocks[0][2][:2]] == [4, 4] and blocks[0][2][1][3] == (-3, [])


def without(eps):
    """the first form minus eps * (x 1 - x 0 / 2) ^ 2"""
    Y = [[scale * y for y in r] for r in blocks[0][3]]
    v = [F(-1, 2), F(1)]
    for i, j in I.product(range(2), repeat=2):
        Y[i][j] -= eps * v[i] * v[j]
    return Y


eps = 4
while True:
    try:
        ldl(without(4 * eps))
    except AssertionError:
        break
    eps *= 2
blocks[0] = (*blocks[0][:3], [[y / scale for y in r] for r in without(eps)])
blocks.append(([], [], [mass], [[F(eps, scale)]]))
tri = [[[int(scale * (Y[i][j] if i == j else 2 * Y[i][j])) for j in range(i + 1)]
        for i in range(len(Y))] for *_, Y in blocks]


# the same list of products as in FourRows.Checker
def mul(p, q):
    return [(a * b, L + K) for a, L in p for b, K in q]


def prod(ps):
    out = [(1, [])]
    for p in reversed(ps):
        out = mul(p, out)
    return out


shift = lambda p: [(a, [tuple(x if x < 8 else x + 8 for x in e) for e in L]) for a, L in p]
free = lambda e: [(1, []), (-1, [e])]
smul = lambda c, p: [(c * a, L) for a, L in p]


def pattern(base, fr):
    return mul([(1, base)], prod([free(e) for e in fr]))


raw = smul(-scale, pattern([], [(0, 2), (0, 4), (0, 6), (2, 4), (2, 6), (4, 6)]))
raw += [(3 * scale // 32, [])]
raw += smul(int(slack * scale), mul([(1, [(0, 2), (1, 2)])], [
    (1, []), (-1, [(2, 8)]), (-1, [(0, 10)]), (-1, [(0, 12)]), (-1, [(2, 12)]),
    (1, [(0, 12), (2, 12)]), (-1, [(0, 14)]), (-1, [(2, 14)]), (1, [(0, 14), (2, 14)])]))
for (base, fr, funs, _), M in zip(blocks, tri):
    s = []
    for i in range(len(funs)):
        for j in range(i + 1):
            s += smul(M[i][j], mul(funs[i], shift(funs[j])))
    raw += mul(pattern(base, fr), s)
for c, base, fr in dens:
    raw += smul(int(scale * c), pattern(base, fr))

# representatives of the products up to the order of the rows and of the labels in a row, and for
# every product a permutation of the places that maps it to its representative
norm = lambda L: frozenset(tuple(sorted(e)) for e in L)


def forms(L):
    """all ways to move the labels of L to the first places of the rows: (new pairs, map)"""
    E = norm(L)
    used = sorted({p for e in E for p in e})
    rows = sorted({row(p) for p in used})
    for target in I.permutations(range(ROWS), len(rows)):
        if set(target) != set(range(len(rows))):
            continue
        groups = [[p for p in used if row(p) == r] for r in rows]
        spots = [[p for p in range(PLACES) if row(p) == t][:len(g)] for t, g in zip(target, groups)]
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
        free_spots = [q for q in range(PLACES) if row(q) == t[r] and q not in f.values()]
        for p in range(PLACES):
            if row(p) == r and p not in g:
                g[p] = q = p - 2 * r + 2 * t[r] if p - 2 * r + 2 * t[r] in free_spots else free_spots[0]
                free_spots.remove(q)
    assert sorted(g.values()) == list(range(PLACES))
    return tuple(g[p] for p in range(PLACES))


def fits(f, g):
    """f and g have a common extension to a permutation along the rows"""
    h = {**g, **f}
    t = {(row(p), row(q)) for p, q in h.items()}
    return (all(h[p] == q for p, q in g.items()) and len(set(h.values())) == len(h)
            and len({a for a, _ in t}) == len(t) == len({b for _, b in t}))


memo = {}
reps, perms, wit = [], [], []
for _, L in raw:
    key = norm(L)
    if key not in memo:
        maps = sorted(forms(L), key=lambda z: z[0])
        rep = maps[0][0]
        if rep not in reps:
            reps.append(rep)
        maps = [f for z, f in maps if z == rep]
        # the first partial map that some f extends consistently
        j, f = next(((j, f) for j, g in enumerate(perms) for f in maps if fits(f, g)),
                    (len(perms), maps[0]))
        if j == len(perms):
            perms.append({})
        perms[j].update(f)
        memo[key] = reps.index(rep), j
    wit.append(memo[key])
perms = [complete(f) for f in perms]
total = [0] * len(reps)
for (a, _), (i, _) in zip(raw, wit):
    total[i] += a
assert not any(total)


# output
def packed(values, bits):
    n = 0
    for v in reversed(values):
        assert v < 1 << bits
        n = n << bits | v
    return hex(n)


def seq(parts, indent, first):
    """parts separated by commas, in lines of at most 100 characters"""
    lines, cur = [], first
    for k, x in enumerate(parts):
        x += ',' if k < len(parts) - 1 else ']'
        if k and len(cur) + 1 + len(x) > 100:
            lines.append(cur)
            cur = ' ' * indent + x
        else:
            cur += (' ' if k else '') + x
    return '\n'.join(lines + [cur])


pairs = lambda L: '[' + ', '.join(f'({i}, {j})' for i, j in L) + ']'
poly = lambda p: [f'({a}, {pairs(L)})' for a, L in p]
matrix = lambda M: ',\n      '.join(seq([str(x) for x in r], 7, '[')
                                    for r in M)


def lookup(values, bits):
    return f'fun i ↦ Nat.mod (Nat.shiftRight {packed(values, bits)} (Nat.mul {bits} i)) (2 ^ {bits})'


code = lambda e: 24 * min(e) + max(e)
digits = lambda g: sum(q << BITS * p for p, q in enumerate(g))
assert len(reps) <= 256 and len(perms) <= 256
size = sum(abs(a) for a, _ in raw).bit_length()
out = ['''import FourRows.Checker

/-! Generated by `scripts/generate.py`. The certificate for four rows: four quadratic forms, the
densities, and the representatives and permutations. The format is described in
`FourRows.Checker`. -/

namespace FourRows
''']
for k, ((base, fr, funs, _), M) in enumerate(zip(blocks, tri)):
    Y = [[F(int(scale * y)) for y in r] for r in blocks[k][3]]
    den, wts, fac = ldl(Y)
    body = ',\n      '.join(seq(poly(f), 7, '[') for f in funs)
    if k == 3:
        body = 'massPoly'
    out.append(f'''/-- The quadratic form number {k}, for {len(funs)} function{'s' * (k < 3)}. -/
def block{k} : Block where
  base := {pairs(base)}
  avoid := {pairs(fr)}
  funs :=
    [ {body} ]
  form :=
    [ {matrix(M)} ]
  den := {den}
  weights :=
{seq([str(x) for x in wts], 5, '    [')}
  factors :=
    [ {matrix(fac)} ]
''')
body = ',\n    '.join(f'⟨{int(scale * c)}, {pairs(b)},\n      {pairs(f)}⟩' for c, b, f in dens)
out.append(f'''/-- The nonnegative multiples of probabilities of patterns. -/
def densities : List Density :=
  [ {body} ]

/-- The certificate for four rows. -/
def certificate : Certificate where
  scale := {scale}
  slack := {int(scale * slack)}
  blocks := [block0, block1, block2, block3]
  densities := densities
  reps := {lookup([sum(1 << code(e) for e in r) for r in reps], 288)}
  numReps := {len(reps)}
  places := {lookup([digits(g) for g in perms], 120)}
  placesInv := {lookup([digits([g.index(p) for p in range(PLACES)]) for g in perms], 120)}
  numPerms := {len(perms)}
  digitBits := {size}
  witness := {packed([i + 256 * j for i, j in wit], 16)}

theorem certificate_valid : certificate.valid = true := by
  decide +kernel

end FourRows
''')
open(sys.argv[2], 'w').write('\n'.join(out))
