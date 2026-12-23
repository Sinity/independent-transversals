"""Writes the Lean files ClearRows/Sets/Data/*.lean and ClearRows/Flow/Data/*.lean.

Use: python3 scripts/generate.py sets n m        (2 <= n <= 5, 1 <= m < n)
     python3 scripts/generate.py flow n          (2 <= n <= 5)

The input is in certificates/. A certificate has one list of terms for each goal. A term is
[rows, conflicts, slack labels, coefficient]: the probability that labels from these rows have
exactly these conflicts, times 1/2 - a for each slack label, where a is its load.
For "sets" there is one goal, P - 1/2^m, where P is the probability that m random rows are without
conflict. For "flow" the goals are the Bernstein coefficients, on [0, 1], of minus the left side
of (D).
Nothing here has to be trusted: Lean checks the result. The functions follow
ClearRows/Certificates/Checker.lean, ClearRows/Sets/Goal.lean and ClearRows/Flow/Goal.lean.
"""
import json
import os
import sys
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, lcm

KIND = sys.argv[1]
n = int(sys.argv[2])
N = comb(n, 2)
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
if KIND == "sets":
    m = int(sys.argv[3])
    NAME, SPACE, FILE = f"Rows{n}Sets{m}", "Sets", f"cm_cert_{n}_{m}.json"
else:
    assert KIND == "flow"
    NAME, SPACE, FILE = f"Rows{n}", "Flow", f"flow_cert_le_{n}.json"
bernstein = json.load(open(f"{ROOT}/certificates/{FILE}"))["bernstein"]
assert len(bernstein) == (1 if KIND == "sets" else N + 1)


def mul(p, q):
    return [(a * b, s + t) for a, s in p for b, t in q]


def pattern(base, avoid):
    p = [(1, [])]
    for e in reversed(avoid):
        p = mul([(1, []), (-1, [e])], p)
    return mul([(1, base)], p)


def row_of(p):
    return p // 2 % n


def slack(i, p):
    if p is None:
        return [(1, [])]
    return [(1, [])] + [(-2, [(p, 4 * n + 2 * r + i)]) for r in range(n) if r != row_of(p)]


def places(rows):
    """The places of the labels: positions 0 to 3 of each row, in the parts 0 and 1."""
    seen, out = {}, []
    for r in rows:
        i = seen[r] = seen.get(r, -1) + 1
        assert i < 4
        out.append(2 * n * (i // 2) + 2 * r + i % 2)
    return out


def term(rows, conflicts, slacks):
    at = places(rows)
    pairs = [(a, b) for a, b in combinations(range(len(rows)), 2) if rows[a] != rows[b]]
    base = [tuple(e) for e in conflicts]
    assert set(base) <= set(pairs) and len(slacks) <= 2
    to = lambda es: [(at[a], at[b]) for a, b in es]
    s = [at[x] for x in slacks] + [None, None]
    return to(base), to([e for e in pairs if e not in base]), s[0], s[1]


def term_poly(t):
    return mul(pattern(t[0], t[1]), mul(slack(0, t[2]), slack(1, t[3])))


def edges(m):
    return [] if m == 0 else edges(m - 1) + [(2 * i, 2 * (m - 1)) for i in range(m - 1)]


def row_sets(k, size):
    if size == 0:
        return [[]]
    if k == 0:
        return []
    return row_sets(k - 1, size) + [[k - 1] + s for s in row_sets(k - 1, size - 1)]


def sets_goal():
    out = []
    for rows in row_sets(n, m):
        at = {2 * r for r in rows}
        out.append((-1, []))
        out += [(2**m * a, s) for a, s in pattern([], [e for e in edges(n) if set(e) & at])]
    return out


def subsets(es):
    return [[]] if not es else subsets(es[1:]) + [[es[0]] + s for s in subsets(es[1:])]


def goal_coeff(k, j):
    choose = lambda a, b: comb(a, b) if a >= 0 else 0
    return (-1 if j % 2 == 0 else 1) * (
        (4 * j * (j - 1) - 4 * (n - 1) * j) * choose(N + 1 - j, k)
        + (4 * (n - 1) * j - 4 * j * (j - 1) - 2 * j - n * (n - 1)) * choose(N - j, k))


def goals():
    """The products of the goals, and the coefficients for each goal."""
    if KIND == "sets":
        goal = sets_goal()
        return [s for _, s in goal], [[a for a, _ in goal]]
    parts = subsets(edges(n))
    return parts, [[goal_coeff(k, len(s)) for s in parts] for k in range(N + 1)]


def canonical(es):
    """A normal form of a set of pairs, and a permutation of the places that leads to it."""
    es = {tuple(sorted(e)) for e in es}
    labels = sorted({p for e in es for p in e})
    best = None
    for order in permutations(labels):
        rows, count, to = {}, {}, {}
        for p in order:
            r = rows.setdefault(row_of(p), len(rows))
            i = count[r] = count.get(r, -1) + 1
            to[p] = 2 * n * (i // 2) + 2 * r + i % 2
        key = tuple(sorted(tuple(sorted((to[a], to[b]))) for a, b in es))
        if best is None or key < best[0]:
            best = key, to, rows
    key, to, rows = best
    rest = iter(r for r in range(n) if r not in rows.values())
    rows = {r: rows[r] if r in rows else next(rest) for r in range(n)}
    full = [None] * (6 * n)
    for r in range(n):
        source = [2 * n * s + 2 * r + i for s in range(3) for i in range(2)]
        target = [2 * n * s + 2 * rows[r] + i for s in range(3) for i in range(2)]
        free = iter(t for t in target if t not in to.values())
        for p in source:
            full[p] = to[p] if p in to else next(free)
    return key, tuple(full)


reps, perms, memo = {}, {}, {}


def match(es):
    es = tuple(es)
    if es not in memo:
        key, full = canonical(es)
        memo[es] = (reps.setdefault(key, len(reps)), perms.setdefault(full, len(perms)))
    return memo[es]


def word(poly):
    w = 0
    for _, es in reversed(poly):
        i, j = match(es)
        w = w << 24 | j << 12 | i
    return w


def code(p, q):
    return 6 * n * min(p, q) + max(p, q)


def digits(x):
    return sum(a << 5 * i for i, a in enumerate(x))


def inverse(x):
    y = [0] * len(x)
    for i, a in enumerate(x):
        y[a] = i
    return y


# ----- the identities, one row for each goal -----
index, terms = {}, []
data = []
for k, row in enumerate(bernstein):
    unit = 2**m * comb(n, m) if KIND == "sets" else comb(N, k)
    coeffs = {}
    for rows, conflicts, slacks, c in row:
        key = json.dumps([rows, conflicts, slacks])
        if key not in index:
            index[key] = len(terms)
            terms.append(term(rows, conflicts, slacks))
        c = Fraction(c) * unit / 2 ** len(slacks)
        coeffs[index[key]] = coeffs.get(index[key], 0) + c
    scale = lcm(*[c.denominator for c in coeffs.values()])
    data.append((scale, {i: int(c * scale) for i, c in coeffs.items()}))

products, goal_coeffs = goals()
polys = [term_poly(t) for t in terms]
goal_word = word([(1, s) for s in products])
words = [word(p) for p in polys]
size = 0
for goal, (scale, coeffs) in zip(goal_coeffs, data):
    total = {}
    items = [(-scale * a, s) for a, s in zip(goal, products)]
    items += [(c * a, s) for i, c in coeffs.items() for a, s in polys[i]]
    for a, s in items:
        i = match(s)[0]
        total[i] = total.get(i, 0) + a
    assert not any(total.values()), "the identity fails"
    size = max(size, sum(abs(a) for a, _ in items))
assert len(reps) < 4096 and len(perms) < 4096


# ----- output -----
def seq(items, indent=4):
    lines, line = [], ""
    for i, x in enumerate(items):
        x += "," if i + 1 < len(items) else ""
        if line and indent + len(line) + 1 + len(x) > 99:
            lines.append(line)
            line = ""
        line += (" " if line else "") + x
    return ("\n" + " " * indent).join(lines + [line])


def tree(values):
    """Table.get goes to the left for an even index."""
    if len(values) == 1:
        return f"(.leaf {hex(values[0])})"
    return f"(.node {tree(values[::2])} {tree(values[1::2])})"


def option(p):
    return "none" if p is None else f"(some {p})"


def pairs(es):
    return "[" + ", ".join(f"({a}, {b})" for a, b in es) + "]"


rep_values = [sum(1 << code(p, q) for p, q in key) for key in reps]
perm_list = list(perms)
terms_text = ",\n    ".join(f"⟨{pairs(b)}, {pairs(a)},\n      {option(s)}, {option(t)}⟩"
                            for b, a, s, t in terms)
rows_text = ",\n    ".join(
    f"⟨{scale},\n      [{seq([str(c.get(i, 0)) for i in range(len(terms))], 6)}]⟩"
    for scale, c in data)
if KIND == "sets":
    about = f"{n} rows and sets of {m} rows"
    checks = f"""theorem check : certificate.check (goalPoly {n} {m}) 0 = true := by
  decide +kernel"""
else:
    about = f"{n} rows and the inequality (D)"
    checks = "\n\n".join(f"""theorem check{k} : certificate.check (goalPoly {n} {N} {k}) {k} = true := by
  decide +kernel""" for k in range(N + 1))
    cases = "\n".join(f"  | {k}, _ => check{k}" for k in range(N + 1))
    checks += f"""

theorem check : ∀ k ≤ {N}, certificate.check (goalPoly {n} {N} k) k = true
{cases}
  | k + {N + 1}, h => absurd h (Nat.not_le.mpr (Nat.lt_add_left k (Nat.lt_succ_self {N})))"""
open(f"{ROOT}/ClearRows/{SPACE}/Data/{NAME}.lean", "w").write(f"""module

public import ClearRows.{SPACE}.Goal

/-! Generated by `scripts/generate.py`. The certificate for {about}.
The format is described in `ClearRows.Certificates.Checker`. -/

@[expose] public section

set_option maxRecDepth 100000

namespace ClearRows.{SPACE}.{NAME}

/-- The representatives of the products and the permutations of the places. -/
def frame : Frame {n} where
  reps := {tree(rep_values)}
  numReps := {len(reps)}
  places := {tree([digits(x) for x in perm_list])}
  placesInv := {tree([digits(inverse(x)) for x in perm_list])}
  numPerms := {len(perms)}
  digitBits := {size.bit_length()}

/-- The certificate. -/
def certificate : Certificate {n} where
  frame := frame
  terms := [
    {terms_text}]
  goalWord := {hex(goal_word)}
  words := [
    {seq([hex(w) for w in words])}]
  rows := [
    {rows_text}]

theorem valid : certificate.valid = true := by
  decide +kernel

{checks}

end ClearRows.{SPACE}.{NAME}
""")
print(f"{KIND} {sys.argv[2:]}: {len(terms)} terms, {len(products) + sum(map(len, polys))} products, "
      f"{len(reps)} representatives, {len(perms)} permutations, {size.bit_length()} bits")
