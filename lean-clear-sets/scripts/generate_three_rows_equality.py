"""Writes MoreClearRows/Certificate.lean from certificates/three_rows_equality.json.

Use: python3 scripts/generate_three_rows_equality.py

A term has the row names of its labels, the factors ["c", a, b] (conflict), ["d", a, b] (no
conflict) and ["s", a] (1/2 minus the conflict mass) and a coefficient, a polynomial in t = n - 7.
The two terms in `extra` are the ones that vanish in the case of equality.
Nothing here has to be trusted: Lean checks the result. The functions follow
ClearRows/Triples/Checker.lean.
"""
import json
import os
from fractions import Fraction
from itertools import permutations, product

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
N0, D, K = 7, 1, 6
certificate = json.load(open(f"{ROOT}/certificates/three_rows_equality.json"))
SCALE = 4 * certificate["denominator"]


# ----- polynomials -----
def cadd(a, b):
    k = max(len(a), len(b))
    return [x + y for x, y in zip(a + [0] * (k - len(a)), b + [0] * (k - len(b)))]


def cmul(a, b):
    out = []
    for i, x in enumerate(a):
        out = cadd(out, [0] * i + [x * y for y in b])
    return out


def minus(r):
    return [N0 - r, D]


def smul(a, p):
    return [(cmul(a, c), e) for c, e in p]


def times(e, p):
    return [(c, [e] + f) for c, f in p]


def joins(r, k, a, p):
    out = []
    for b in range(r):
        if b != a % 6:
            out += times((a, 6 * k + b), p)
    return out + (smul(minus(r), times((a, 6 * k + r), p)) if r < K else [])


def lower(r, c, p):
    first = [s for a in range(r) for s in joins(r, 0, a, p)]
    return smul(minus(c), p) + smul([-1], first + smul(minus(r), joins(r + 1, 0, r, p)))


def term_poly(t):
    rows, base, none, slack, coeff = t
    p = [([1], base)]
    for e in reversed(none):
        p = p + smul([-1], times(e, p))
    for i, a in enumerate(slack):
        p = p + smul([-2], joins(rows + i, 3 + i, a, p))
    return smul(coeff, p)


def term(t):
    seen, at = {}, []
    for r in t["rows"]:
        k = seen[r] = seen.get(r, -1) + 1
        at.append(6 * k + r)
    rows = max(t["rows"]) + 1
    pairs = {x: [(at[f[1]], at[f[2]]) for f in t["factors"] if f[0] == x] for x in "cd"}
    slack = [at[f[1]] for f in t["factors"] if f[0] == "s"]
    coeff = t["coeff"] if isinstance(t["coeff"], list) else [t["coeff"]]
    coeff = [Fraction(c) * SCALE / certificate["denominator"] / 2 ** len(slack) for c in coeff]
    for r in range(rows):
        coeff = cmul(coeff, minus(r))
    assert all(c.denominator == 1 and c >= 0 for c in coeff)
    return rows, pairs["c"], pairs["d"], slack, [int(c) for c in coeff]


# ----- permutations of the places -----
memo = {}


def canonical(es):
    """A normal form of a set of pairs, and a permutation of the places that leads to it."""
    es = frozenset(tuple(sorted(e)) for e in es)
    if es not in memo:
        used = sorted({p for e in es for p in e})
        names = sorted({p % 6 for p in used})
        copies = [[p for p in used if p % 6 == r] for r in names]
        best = None
        for q in permutations(range(len(names))):
            for cs in product(*[permutations(range(len(c))) for c in copies]):
                to = {p: 6 * k + r for r, c, ks in zip(q, copies, cs) for p, k in zip(c, ks)}
                key = tuple(sorted(tuple(sorted((to[a], to[b]))) for a, b in es))
                if best is None or key < best[0]:
                    best = key, to, dict(zip(names, q))
        key, to, rows = best
        rest = iter(r for r in range(K) if r not in rows.values())
        full = list(range(30))
        for r in range(K):
            s = rows[r] if r in rows else next(rest)
            free = iter(p for p in range(s, 30, 6) if p not in to.values())
            for p in range(r, 30, 6):
                full[p] = to[p] if p in to else next(free)
        memo[es] = key, tuple(full)
    return memo[es]


# ----- the identity -----
terms = [term(t) for t in certificate["terms"]]
extra = [term(t) for t in certificate["extra"]]
goal = smul([SCALE], lower(4, 2, lower(2, 1, lower(0, 0, [([1], [])]))))
goal.append((cmul([-(SCALE // 8)], cmul(minus(0), cmul(minus(1), minus(2)))), []))
assert SCALE % 8 == 0
for t in extra:
    goal += smul([-1], term_poly(t))
everything = [s for t in terms for s in term_poly(t)] + smul([-1], goal)
total, perms, word = {}, {}, []
for c, es in everything:
    key, full = canonical(es)
    total[key] = cadd(total.get(key, []), c)
    word.append(perms.setdefault(full, len(perms)))
assert not any(any(c) for c in total.values()), "the identity fails"
print(f"{len(terms)} terms, {len(everything)} products, {len(total)} shapes, "
      f"{len(perms)} permutations")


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


def digits(x):
    return sum(a << 5 * i for i, a in enumerate(x))


def inverse(x):
    y = [0] * len(x)
    for i, a in enumerate(x):
        y[a] = i
    return y


def show(t):
    r, b, n, s, c = t
    line = f"⟨{r}, {b}, {n}, {s},\n      {c}⟩"
    return line if len(line) > 100 else line.replace("\n     ", "")


out = f"""module

public import ClearRows.Triples.Checker

/-!
# The certificate for three rows, with equality

Written by `scripts/generate_three_rows_equality.py` from `certificates/three_rows_equality.json`.
-/

@[expose] public section

namespace ClearRows.Triples.Equality

/-- The weight that is missing in the conflicts of one label. -/
def slack : Term := {show(extra[0])}

/-- One label with conflicts in two rows. -/
def two : Term := {show(extra[1])}

/-- The terms. -/
def terms : List Term := [
    {seq([show(t) for t in terms])}]

/-- Permutations of the places, with their inverses. -/
def perms : List (Nat × Nat) := [
    {seq([f"({hex(digits(x))}, {hex(digits(inverse(x)))})" for x in perms])}]

/-- The numbers of the permutations for all products. -/
def word : List Nat := [
    {seq([str(i) for i in word])}]

/-- The goal for at least seven rows, without the terms `slack` and `two`. -/
def goal : Poly :=
  largeGoal {SCALE // 8} ++ (Poly.smul [-1] (slack.poly ⟨7, 1, 6⟩) ++
    Poly.smul [-1] (two.poly ⟨7, 1, 6⟩))

set_option maxRecDepth 100000 in
theorem check : certifies ⟨7, 1, 6⟩ terms goal perms word = true := by
  decide +kernel

end ClearRows.Triples.Equality
"""
open(f"{ROOT}/MoreClearRows/Certificate.lean", "w").write(out)
