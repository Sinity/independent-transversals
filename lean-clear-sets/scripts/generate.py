"""Writes ClearSets/FourRows/Data/*.lean from certificates/rows28.json.

Use: python3 scripts/generate.py

A certificate has a list of terms. A term has the row names of its labels, the factors
["c", a, b] (conflict), ["d", a, b] (no conflict) and ["s", a] (1/2 minus the conflict mass), and a
polynomial in t = n - 28 as coefficient. The terms are written in blocks. The sum of a block is
written out, and the last files add these sums.
Nothing here has to be trusted: Lean checks the result. The functions follow
ClearSets/FourRows/Checker.lean.
"""
import json
import os
from collections import Counter
from fractions import Fraction
from math import lcm

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
N0, K, COPIES = 28, 8, 6
PLACES = K * COPIES
BLOCK = 600        # products in a block of terms
certificate = json.load(open(f"{ROOT}/certificates/rows28.json"))
C = lcm(*(Fraction(c).denominator for t in certificate["terms"] for c in t["coeff"]))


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
    return [N0 - r, 1]


def falling(m, a):
    for r in range(m):
        a = cmul(minus(r), a)
    return a


def reduce(m, a):
    """The quotient of a by n (n - 1) ... (n - m + 1)."""
    for r in range(m):
        q, rest = [], 0
        for x in reversed(a):                   # division by t + (N0 - r)
            q.append(rest)
            rest = x - rest * (N0 - r)
        assert rest == 0
        a = q[:0:-1]
    while a and a[-1] == 0:
        a = a[:-1]
    return a


def smul(a, p):
    return [(cmul(a, c), e) for c, e in p]


def times(e, p):
    return [(c, [e] + f) for c, f in p]


def joins(r, k, a, p):
    out = []
    for b in range(r):
        if b != a % K:
            out += times((a, K * k + b), p)
    return out + (smul(minus(r), times((a, K * k + r), p)) if r < K else [])


def lower(r, c, m, p):
    first = [s for a in range(r) for s in joins(r, 0, a, p)]
    return smul(minus(c), p) + smul([-m], first + smul(minus(r), joins(r + 1, 0, r, p)))


def term(t):
    seen, at = {}, []
    for r in t["rows"]:
        k = seen[r] = seen.get(r, -1) + 1
        at.append(K * k + r)
    pairs = {x: [(at[f[1]], at[f[2]]) for f in t["factors"] if f[0] == x] for x in "cd"}
    slack = [at[f[1]] for f in t["factors"] if f[0] == "s"]
    coeff = [Fraction(c) * 16 * C / 2 ** len(slack) for c in t["coeff"]]
    assert all(c.denominator == 1 and c >= 0 for c in coeff)
    return max(t["rows"]) + 1, max(seen.values()) + 1, pairs["c"], pairs["d"], slack, [
        int(c) for c in coeff]


def term_poly(t):
    rows, copies, base, none, slack, coeff = t
    p = [([1], base)]
    for e in reversed(none):
        p = p + smul([-1], times(e, p))
    for i, a in enumerate(slack):
        p = p + smul([-2], joins(rows + i, copies + i, a, p))
    return smul(falling(rows, coeff), p)


# ----- permutations of the places -----
memo = {}


def canonical(es):
    """A normal form of a set of pairs, and a permutation of the places that leads to it."""
    es = frozenset(tuple(sorted(e)) for e in es)
    if es not in memo:
        used = sorted({p for e in es for p in e})
        near = {p: [] for p in used}
        for a, b in es:
            near[a].append(b)
            near[b].append(a)
        mates = {p: [q for q in used if q != p and q % K == p % K] for p in used}

        def refine(col):
            while True:
                key = {p: (col[p], sorted(col[q] for q in near[p]),
                           sorted(col[q] for q in mates[p]))
                       for p in used}
                rank = sorted(map(repr, key.values()))
                rank = {x: i for i, x in enumerate(dict.fromkeys(rank))}
                new = {p: rank[repr(key[p])] for p in used}
                if len(set(new.values())) == len(set(col.values())):
                    return new
                col = new

        def search(col):
            col = refine(col)
            count = Counter(col.values())
            twice = [c for c in sorted(count) if count[c] > 1]
            if twice:
                return min((search({p: 2 * col[p] + (p != q and col[p] == twice[0]) for p in used})
                            for q in used if col[q] == twice[0]), key=lambda x: x[0])
            names, copies, to = {}, Counter(), {}
            for p in sorted(used, key=col.get):
                r = names.setdefault(p % K, len(names))
                to[p] = K * copies[r] + r
                copies[r] += 1
            return tuple(sorted(tuple(sorted((to[a], to[b]))) for a, b in es)), to, names

        key, to, names = search({p: 0 for p in used}) if used else ((), {}, {})
        rest = iter(r for r in range(K) if r not in names.values())
        full = list(range(PLACES))
        for r in range(K):
            s = names[r] if r in names else next(rest)
            free = iter(p for p in range(s, PLACES, K) if p not in to.values())
            for p in range(r, PLACES, K):
                full[p] = to[p] if p in to else next(free)
        memo[es] = key, tuple(full)
    return memo[es]


def collect(p):
    """The sum of the products by their normal forms."""
    total = {}
    for c, es in p:
        key = canonical(es)[0]
        total[key] = cadd(total.get(key, []), c)
    return {key: c for key, c in total.items() if any(c)}


def build(total):
    """Normal forms with the factor n (n - 1) ... for their rows taken out."""
    out = []
    for key, c in sorted(total.items()):
        m = len({p % K for e in key for p in e})
        out.append((m, reduce(m, c), list(key)))
    return out


def unbuild(l):
    return [(falling(m, a), e) for m, a, e in l]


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
    return sum(a << 6 * i for i, a in enumerate(x))


def inverse(x):
    y = [0] * len(x)
    for i, a in enumerate(x):
        y[a] = i
    return y


def number(x):
    return str(x) if abs(x) < 10 ** 12 else ("-" if x < 0 else "") + hex(abs(x))


def coeffs(a):
    return "[" + ", ".join(map(number, a)) + "]"


def show_poly(l):
    return seq([f"({m}, {coeffs(a)}, {e})" for m, a, e in l])


def word(p):
    """The proof that the products of p cancel."""
    total, perms, w = {}, {}, []
    for c, es in p:
        key, full = canonical(es)
        total[key] = cadd(total.get(key, []), c)
        w.append(perms.setdefault(full, len(perms)))
    assert not any(any(c) for c in total.values()), "the identity fails"
    show = seq([f"({hex(digits(x))}, {hex(digits(inverse(x)))})" for x in perms])
    return len(perms), f"""/-- Permutations of the places, with their inverses. -/
def perms : List (Nat × Nat) := [
    {show}]

/-- The numbers of the permutations for all products. -/
def word : List Nat := [
    {seq([str(i) for i in w])}]
"""


def write(name, title, body, imports=("ClearSets.FourRows.Checker",)):
    head = "\n".join(f"public import {i}" for i in imports)
    with open(f"{ROOT}/ClearSets/FourRows/Data/{name}.lean", "w") as f:
        f.write(f"""module

{head}

/-!
# {title}

Written by `scripts/generate.py` from `certificates/rows28.json`.
-/

@[expose] public section

namespace ClearSets.FourRows.{name}

{body}
end ClearSets.FourRows.{name}
""")


def main():
    # the goal
    third_step = lower(4, 2, 1, lower(2, 1, 1, lower(0, 0, 1, [([1], [])])))
    third = build(collect(third_step))
    two_step = lower(3, 0, 2, [(falling(3, [1]), [(0, 1), (0, 2)])])
    two = build(collect(two_step))
    goal = smul([16 * C], lower(6, 3, 1, unbuild(third)))
    goal += smul(cmul(minus(0), [-4 * C]), lower(5, 0, 2, unbuild(two)))
    goal += [(falling(4, [-C]), [])]
    write("Goal", "The goal for at least 28 rows", f"""/-!
Here `H` is the sum of the numbers `h i` of conflicts of all labels. The polynomials `third` and
`twoAt` are products that have been collected up to permutations of the places.
-/

/-- The product `(n - H) * (n - H - 1) * (n - H - 2)`. -/
def third : Poly := .build large [
    {show_poly(third)}]

/-- The product of `n`, the number of ordered pairs of conflicts at a label and `n - 2 * H`. -/
def twoAt : Poly := .build large [
    {show_poly(two)}]

/-- The product `16 * c * (n - H) * (n - H - 1) * (n - H - 2) * (n - H - 3)` minus
`4 * c * n * (∑ i, h i * (h i - 1)) * (n - 2 * H) ^ 2` and `c * n * (n - 1) * (n - 2) * (n - 3)`. -/
def goal (c : Nat) : Poly :=
  Poly.smul [16 * (c : Int)] (Poly.lower large 6 3 1 third) ++
    (Poly.smul ((large.minus 0).mul [-4 * (c : Int)]) (Poly.lower large 5 0 2 twoAt) ++
      [(Coeff.falling large 4 [-(c : Int)], [])])

namespace Third

{word(third_step + smul([-1], unbuild(third)))[1]}
theorem check : cancels 8 perms word (Poly.lower large 4 2 1 (Poly.lower large 2 1 1
    (Poly.lower large 0 0 1 [([1], [])])) ++ Poly.smul [-1] third) = true := by
  decide +kernel

end Third

namespace TwoAt

{word(two_step + smul([-1], unbuild(two)))[1]}
theorem check : cancels 8 perms word (Poly.lower large 3 0 2
    [(Coeff.falling large 3 [1], [(0, 1), (0, 2)])] ++ Poly.smul [-1] twoAt) = true := by
  decide +kernel

end TwoAt
""")
    # blocks of terms with similar products
    terms = []
    for t in map(term, certificate["terms"]):
        p = term_poly(t)
        terms.append((sorted((canonical(e)[0] for _, e in p), key=lambda k: (-len(k), k)), t, p))
    terms.sort(key=lambda x: x[0])
    blocks, size = [[]], 0
    for x in terms:
        if size + len(x[2]) > BLOCK:
            blocks.append([])
            size = 0
        blocks[-1].append(x)
        size += len(x[2])
    sums = []
    for i, block in enumerate(blocks):
        products = [s for x in block for s in x[2]]
        total = build(collect(products))
        sums.append(total)
        everything = products + smul([-1], unbuild(total))
        n, proof = word(everything)
        print(f"Block{i}: {len(block)} terms, {len(products)} products, {len(total)} shapes, "
              f"{n} permutations")
        show = [f"⟨{r}, {k}, {b}, {d}, {s},\n      {coeffs(c)}⟩"
                for _, (r, k, b, d, s, c), _ in block]
        write(f"Block{i}", f"The certificate for at least 28 rows, part {i}", f"""/-- The terms. -/
def terms : List Term := [
    {seq(show)}]

/-- The sum of the terms. -/
def total : Poly := .build large [
    {show_poly(total)}]

{proof}
set_option maxRecDepth 100000 in
theorem check : certifies large terms total perms word = true := by
  decide +kernel
""")
    everything = [s for x in sums for s in unbuild(x)] + smul([-1], goal)
    n, proof = word(everything)
    print(f"Sum: {len(goal)} products in the goal, {len(everything)} products, {n} permutations")
    write("Sum", "The sum of the blocks", f"""/-- The sums of the blocks. -/
def blocks : List Poly := [
    {seq([f"Block{i}.total" for i in range(len(sums))])}]

/-- The factor of the goal. -/
def factor : Nat := {hex(C)}

{proof}
set_option maxRecDepth 100000 in
theorem check :
    cancels 8 perms word (blocks.flatten ++ Poly.smul [-1] (Goal.goal factor)) = true := by
  decide +kernel

/-- Each block has been checked. -/
theorem checks : ∀ p ∈ blocks, ∃ terms perms word, certifies large terms p perms word = true := by
  simp only [blocks, List.forall_mem_cons]
  exact ⟨{seq([f"⟨_, _, _, Block{i}.check⟩" for i in range(len(sums))])}, by simp⟩
""", ["ClearSets.FourRows.Data.Goal"] + [
        f"ClearSets.FourRows.Data.Block{i}" for i in range(len(sums))])


if __name__ == "__main__":
    main()
