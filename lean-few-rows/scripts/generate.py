"""Turn a certificate into Lean data: python generate.py CERTIFICATE.json DIR

Input: {"rows": n, "terms": [...]}. P(no conflict) - 2 / 2^n is the sum over the terms of weight
times the mean of [the pairs in conflict are conflicts, those in free_of_conflict are not] times
the product over x in slack of (1/2 - conflict mass of x). Label i of a term lies in row rows[i].
The first terms are those of `HasEqualityTerms` in `FewRows/Equality.lean`.

Output: DIR/Rows<n>.lean and DIR/Rows<n>/*.lean with the same terms for `FewRows.Checker`, and a
representative and a permutation for every product. The check is cut into pieces of at most PIECE
products and PERMS permutations, to limit the memory."""
import json
import os
import sys
from fractions import Fraction
from math import lcm

DIGIT, PIECE, PERMS = 24, 4200, 200
data, out = json.load(open(sys.argv[1])), sys.argv[2]
n = data["rows"]
m = n * n


# Representatives and permutations

reps, perms, perm_id, seen = [], [], {}, {}


def edge(p, q):
    return (p, q) if p < q else (q, p)


def swaps(sizes):
    """Generators of the permutations of the places that keep the shape."""
    gens = []
    for r, s in enumerate(sizes):
        gens += [{n*r+k: n*r+k+1, n*r+k+1: n*r+k} for k in range(s - 1)]
        if r and s and sizes[r-1] == s:
            gens.append({n*a+k: n*(2*r-1-a)+k for a in (r-1, r) for k in range(s)})
    return gens


def explore(edges, sizes):
    """Give all patterns in the orbit of `edges` the same representative, with permutations."""
    i = len(reps)
    reps.append(edges)
    start = {n*r+k: n*r+k for r, s in enumerate(sizes) for k in range(s)}
    seen[edges] = (i, start)
    todo, gens = [edges], swaps(sizes)
    while todo:
        e = todo.pop()
        to = seen[e][1]
        for g in gens:
            f = frozenset(edge(g.get(p, p), g.get(q, q)) for p, q in e)
            if f not in seen:
                seen[f] = (i, {g.get(p, p): to[p] for p in start})
                todo.append(f)


def extend(part):
    """Extend an injection of places along the rows to a permutation of places and one of rows."""
    rows = {}
    for p, q in part.items():
        assert rows.setdefault(p // n, q // n) == q // n
    rest = [r for r in range(n) if r not in rows.values()]
    for r in range(n):
        if r not in rows:
            rows[r] = r if r in rest else rest[0]
            rest.remove(rows[r])
    places = [part.get(p) for p in range(m)]
    for r in range(n):
        rest = [q for q in range(n*rows[r], n*rows[r] + n) if q not in part.values()]
        for k in range(n):
            if places[n*r+k] is None:
                q = n*rows[r] + k
                places[n*r+k] = q if q in rest else rest[0]
                rest.remove(places[n*r+k])
    return tuple(places), tuple(rows[r] for r in range(n))


def find(edges):
    """The numbers of the representative and of the permutation for a product of conflicts."""
    by = {}
    for p in sorted({p for e in edges for p in e}):
        by.setdefault(p // n, []).append(p)
    order = sorted(by, key=lambda r: (-len(by[r]), r))
    to = {p: n*a+k for a, r in enumerate(order) for k, p in enumerate(by[r])}
    e = frozenset(edge(to[p], to[q]) for p, q in edges)
    if e not in seen:
        explore(e, tuple(len(by[r]) for r in order))
    i, more = seen[e]
    perm = extend({p: more[to[p]] for p in to})
    if perm not in perm_id:
        perm_id[perm] = len(perms)
        perms.append(perm)
    return i, perm_id[perm]


# Terms, in the form (neg, mult, base, singles, slacks, witness)

def leaves(base, factors, o=0):
    """The products in the expansion of the factors, with their numbers."""
    if not factors:
        yield o, base
        return
    k = len(factors[0]) + 1
    yield from leaves(base, factors[1:], o*k)
    for j, e in enumerate(factors[0]):
        yield from leaves(base | {e}, factors[1:], o*k + j + 1)


def term(neg, mult, base, singles, slacks):
    factors = [[e] for e in singles] + [[edge(x, z) for z in zs] for x, zs in slacks]
    witness = 0
    for o, e in leaves(frozenset(base), factors):
        i, j = find(e)
        assert i < 4096 and j < 4096
        witness += (i + 4096*j) << (DIGIT*o)
    return neg, mult, base, singles, slacks, witness


def input_term(t):
    rows = t["rows"]
    place = [n*r + rows[:i].count(r) for i, r in enumerate(rows)]
    used = [rows.count(r) for r in range(n)]
    slacks = []
    for x in t["slack"]:
        fresh = [n*r + used[r] for r in range(n) if r != rows[x]]
        for z in fresh:
            used[z // n] += 1
        slacks.append((place[x], fresh))
    mult = Fraction(t["weight"]) * D / 2**len(slacks)
    assert mult.denominator == 1 and mult > 0
    base, singles = ([edge(place[a], place[b]) for a, b in t[key]]
                     for key in ("conflict", "free_of_conflict"))
    return term(False, int(mult), base, singles, slacks)


D = lcm(2**(n-1), *(Fraction(t["weight"]).denominator * 2**len(t["slack"]) for t in data["terms"]))
const = 2*D // 2**n
pairs = [(n*r, n*s) for s in range(n) for r in range(s)]
split = max(0, len(pairs) - 12)  # so many factors of "no conflict" are multiplied out
goal = []
for o in range(2**split):
    base = [pairs[i] for i in range(split) if o >> (split-1-i) & 1]
    goal.append(term(len(base) % 2 == 0, D, base[::-1], pairs[split:], []))
unit = term(False, const, [], [], [])
rest = [input_term(t) for t in data["terms"]]
terms = goal + [unit] + rest


# Coefficients and pieces

products = [2**len(t[3]) * n**len(t[4]) for t in terms]
bits = sum(t[1] * 2**len(t[3]) * (2*n-1)**len(t[4]) for t in terms).bit_length()


def coefficients(t):
    """The number that `Certificate.total` computes for one term."""
    neg, mult, _, singles, slacks, witness = t
    sizes = [(1, 1)] * len(singles) + [(2, len(zs)) for _, zs in slacks]

    def rec(i, neg, mult, o):
        if i == len(sizes):
            rep = (witness >> (DIGIT*o)) % 4096
            return mult << (bits * (rep + len(reps) * neg))
        k, l = sizes[i]
        o *= l + 1
        return rec(i+1, neg, mult, o) + sum(
            rec(i+1, not neg, mult*k, o + a + 1) for a in range(l))
    return rec(0, neg, mult, 0)


pieces, start = [], 0  # first term, number of terms, coefficients
while start < len(terms):
    end = start + 1
    while end < len(terms) and sum(products[start:end+1]) <= PIECE:
        end += 1
    pieces.append((start, end - start, sum(map(coefficients, terms[start:end]))))
    start = end
total = sum(p[2] for p in pieces)
half = 2**(bits * len(reps))
assert total % half == total // half
perm_pieces = [(a, min(PERMS, len(perms) - a)) for a in range(0, len(perms), PERMS)]
print(f"{n} rows: {len(terms)} terms, {sum(products)} products, {len(reps)} representatives,",
      f"{len(perms)} permutations, {bits} bits, {len(pieces)} + {len(perm_pieces)} pieces",
      file=sys.stderr)


# Lean files

name, Name = f"rows{n}", f"Rows{n}"
folder = os.path.join(out, Name)
os.makedirs(folder, exist_ok=True)
for f in os.listdir(folder):
    os.remove(os.path.join(folder, f))


def write(file, imports, doc, body):
    with open(os.path.join(out, file), "w") as f:
        f.write("module\n\n" + "".join(f"public import {i}\n" for i in imports) + f"""
/-! Generated by `scripts/generate.py`. {doc} -/

@[expose] public section

namespace FewRows

{body}
end FewRows
""")


def show_pairs(l):
    return "[" + ", ".join(f"({p}, {q})" for p, q in l) + "]"


def show_term(t):
    neg, mult, base, singles, slacks, witness = t
    return (f"⟨{str(neg).lower()}, {mult}, {show_pairs(base)}, {show_pairs(singles)}, "
            f"{[(x, zs) for x, zs in slacks]}, {hex(witness)}⟩")


def table(l, width):
    """A function on the numbers below `len(l)`, stored as one number."""
    packed = hex(sum(x << (width*i) for i, x in enumerate(l)))
    return f"fun i ↦ Nat.mod (Nat.shiftRight {packed} (Nat.mul {width} i)) (2 ^ {width})"


def permutations(l, inverse=False):
    if inverse:
        l = [[p.index(i) for i in range(len(p))] for p in l]
    return table([sum(d << (6*i) for i, d in enumerate(p)) for p in l], 6 * len(l[0]))


places, rows = [p for p, _ in perms], [r for _, r in perms]
masks = [sum(1 << (m*p + q) for p, q in r) for r in reps]
separator = ",\n   "
args = f"{n} {D} {const} {split} {name}Witness {hex(unit[5])} {name}Terms"
write(f"{Name}/Terms.lean", ["FewRows.Checker"], f"""The certificate for {n} rows: representatives,
permutations, and the nonnegative terms. The format is described in `FewRows.Checker`.""",
f"""/-- Representatives and permutations for {n} rows. -/
noncomputable def {name} : Certificate where
  reps := {table(masks, m*m)}
  numReps := {len(reps)}
  places := {permutations(places)}
  placesInv := {permutations(places, True)}
  rows := {permutations(rows)}
  rowsInv := {permutations(rows, True)}
  numPerms := {len(perms)}
  digitBits := {bits}

/-- The nonnegative terms for {n} rows. -/
noncomputable def {name}Terms : List Term :=
  [{separator.join(map(show_term, rest))}]

/-- The witnesses for the terms of "no conflict". -/
noncomputable def {name}Witness : Nat → Nat :=
  {table([t[5] for t in goal], DIGIT * 2**len(goal[0][3]))}

/-- All terms for {n} rows. Their sum is zero. -/
noncomputable def {name}All : List Term :=
  allTerms {args}

theorem {name}_terms : {name}Terms.all (Certificate.termValid {n}) = true := by decide +kernel

theorem {name}_places : {name}All.all (Certificate.placesValid {n}) = true := by decide +kernel

theorem {name}_size : Certificate.size {name}All < 2 ^ {bits} := by decide +kernel
""")

modules = []


def write_pieces(kind, doc, groups):
    for i, group in enumerate(groups):
        write(f"{Name}/{kind}{i}.lean", [f"FewRows.Data.{Name}.Terms"], doc,
              "set_option Elab.async false\n\n" + "\n".join(group))
        modules.append(f"FewRows.Data.{Name}.{kind}{i}")


groups, load = [[]], 0
for i, (a, k, s) in enumerate(pieces):
    cost = sum(products[a:a+k])
    if groups[-1] and load + cost > 4 * PIECE:
        groups.append([])
        load = 0
    load += cost
    groups[-1].append(f"""theorem {name}_total_{i} :
    {name}.total {n} (({name}All.drop {a}).take {k}) = some {hex(s)} := by
  decide +kernel
""")
write_pieces("Total", f"The coefficients of the terms for {n} rows.", groups)
checks = [f"""theorem {name}_perms_{i} :
    Certificate.allBelow {k} (fun j ↦ {name}.permValid {n} ({a} + j)) = true := by
  decide +kernel
""" for i, (a, k) in enumerate(perm_pieces)]
write_pieces("Perms", f"The permutations for {n} rows.",
             [checks[i:i+4] for i in range(0, len(checks), 4)])

sums = f"(by decide +kernel : {name}.total {n} ({name}All.drop {len(terms)}) = some 0)"
for i, (a, k, _) in reversed(list(enumerate(pieces))):
    sums = f"(Certificate.total_drop (a := {a}) (b := {k}) {name}_total_{i} <|\n      {sums})"
order = "fun _ h ↦ absurd h (Nat.not_lt_zero _)"
for i, (a, k) in enumerate(perm_pieces):
    order = (f"Certificate.forall_lt_add (f := {name}.permValid {n}) (a := {a}) (b := {k}) "
             f"({order})\n      {name}_perms_{i}")
write(f"{Name}.lean", ["FewRows.Equality"] + modules, f"The certificate for {n} rows is valid.",
f"""/-- The certificate for {n} rows proves the bound `2 / 2 ^ {n}`. -/
theorem {name}_proves : {name}.Proves {args}
    {hex(total)} where
  pos := by decide
  ratio := by decide +kernel
  perms := {order}
  terms := {name}_terms
  places := {name}_places
  size_lt := {name}_size
  total_eq := {sums}.trans
      (by decide +kernel)
  halves := by decide +kernel

theorem {name}_hasEqualityTerms : HasEqualityTerms {n} {name}Terms :=
  ⟨_, _, _, _, _, _, _, _, by decide, by decide, by decide, rfl,
    {"fun _ ↦ ⟨_, _, _, by decide, rfl⟩" if n >= 6 else "fun h ↦ absurd h (by decide)"}⟩
""")
