"""Writes ClearRows/Triples/Data/Rows<n>.lean from certificates/triples_<n>.json.

Use: python3 scripts/generate_triples.py n        (n = 4, 5, 6, or 7 for all n >= 7)

A certificate has a list of terms. A term has the row names of its labels, the factors
["c", a, b] (conflict), ["d", a, b] (no conflict) and ["s", a] (1/2 minus the conflict mass) and a
coefficient; for n >= 7 this is a polynomial in t = n - 7. For n <= 6, `phi` is a lower bound for
u (u - 1) (u - 2) as a sum over conflict graphs, times the denominator.
Nothing here has to be trusted: Lean checks the result. The functions follow
ClearRows/Triples/Checker.lean.
"""
import json
import os
import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from math import perm

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
N0 = int(sys.argv[1])
D = int(N0 == 7)
K = min(N0, 6)
certificate = json.load(open(f"{ROOT}/certificates/triples_{N0}.json"))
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


# ----- the bound for all conflict graphs -----
name_pairs = [(a, b) for b in range(K) for a in range(b)]


def tree(p):
    """The tree of a polynomial, given by a dictionary from sorted tuples of pair numbers."""
    def build(i, items):
        if not items:
            return None
        if i == len(name_pairs):
            return sum(c for _, c in items)
        left = [x for x in items if not x[0] or x[0][0] != i]
        right = [(m[1:], c) for m, c in items if m and m[0] == i]
        return build(i + 1, left) if not right and all(not m for m, _ in left) else (
            build(i + 1, left), build(i + 1, right))
    return build(0, list(p.items()))


def tree_poly(t, i, factors):
    if t is None:
        return []
    if isinstance(t, int):
        return [([t], factors)]
    return tree_poly(t[0], i + 1, factors) + tree_poly(t[1], i + 1, [name_pairs[i]] + factors)


def phi():
    number = {e: i for i, e in enumerate(name_pairs)}
    out = {}
    for f in certificate["phi"]:
        for q in permutations(range(K), len(f["rows"])):
            place = [q[r] for r in f["rows"]]
            m = tuple(sorted(number[tuple(sorted((place[a], place[b])))] for a, b in f["edges"]))
            out[m] = out.get(m, 0) + f["coeff"] * SCALE // certificate["denominator"]
    return {m: c for m, c in out.items() if c}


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
number = N0 * (N0 - 1) * (N0 - 2)
if D:
    goal = smul([SCALE], lower(4, 2, lower(2, 1, lower(0, 0, [([1], [])]))))
    goal.append((cmul([-(SCALE // 8)], cmul(minus(0), cmul(minus(1), minus(2)))), []))
    assert SCALE % 8 == 0
else:
    bound = tree(phi())
    goal = tree_poly(bound, 0, []) + [([-(SCALE * number // 8)], [])]
    assert SCALE * number % 8 == 0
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


def show_tree(t):
    if t is None:
        return "O"
    if isinstance(t, int):
        return f"L ({t})"
    return f"N ({show_tree(t[0])}) ({show_tree(t[1])})".replace("(O)", "O")


def wrap(text, indent=2):
    lines, line = [], ""
    for x in text.split(" "):
        if line and indent + len(line) + 1 + len(x) > 99:
            lines.append(line)
            line = ""
        line += (" " if line else "") + x
    return ("\n" + " " * indent).join(lines + [line])


show = [f"⟨{r}, {b}, {n}, {s},\n      {c}⟩" for r, b, n, s, c in terms]
show = [x if len(x) > 100 else x.replace("\n     ", "") for x in show]
rows = "at least seven rows" if D else f"{['four', 'five', 'six'][N0 - 4]} rows"
out = f"""module

public import ClearRows.Triples.Checker

/-!
# The certificate for {rows}

Written by `scripts/generate_triples.py {N0}` from `certificates/triples_{N0}.json`.
-/

@[expose] public section

namespace ClearRows.Triples.Rows{N0}

/-- The terms. -/
def terms : List Term := [
    {seq(show)}]

/-- Permutations of the places, with their inverses. -/
def perms : List (Nat × Nat) := [
    {seq([f"({hex(digits(x))}, {hex(digits(inverse(x)))})" for x in perms])}]

/-- The numbers of the permutations for all products. -/
def word : List Nat := [
    {seq([str(i) for i in word])}]
"""
if D:
    out += f"""
set_option maxRecDepth 100000 in
theorem check : certifies ⟨7, 1, 6⟩ terms (largeGoal {SCALE // 8}) perms word = true := by
  decide +kernel
"""
else:
    out += f"""
/-- The bound for all conflict graphs. -/
def bound : Tree :=
  let O := Tree.zero
  let L := Tree.leaf
  let N := Tree.node
  {wrap(show_tree(bound))}

set_option maxRecDepth 100000 in
theorem check :
    smallCertifies {N0} {SCALE} {SCALE * number // 8} terms bound perms word = true := by
  decide +kernel
"""
out += f"""
end ClearRows.Triples.Rows{N0}
"""
open(f"{ROOT}/ClearRows/Triples/Data/Rows{N0}.lean", "w").write(out)
