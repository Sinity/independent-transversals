"""Writes ClearSets/FourRows/Rows*/*.lean from certificates/rows*.json.

Use: python3 scripts/generate.py [name ...]     (names: Rows4 ... Rows10 Rows28)

A certificate has a list of terms. A term has the row names of its labels, the factors
["c", a, b] (conflict), ["d", a, b] (no conflict) and ["s", a] (1/2 minus the conflict mass), and a
coefficient. The sum of the terms is the mean of phi minus n (n - 1) (n - 2) (n - 3) / 16. Here phi is
a combination of h^j and h^j sum_i binomial(h_i, r), where h_i is the number of conflicts in the row
i and h = H / 2 is the number of all conflicts. For Rows10 (n = 10 + t) and Rows28 (n = 28 + t) the
coefficients are polynomials in t.
The terms are written in blocks. The sum of a block is written out, and Sum.lean adds these sums.
Nothing here has to be trusted: Lean checks the result. The functions follow
ClearSets/FourRows/Checker.lean.
"""
import json
import os
import sys
from collections import Counter
from fractions import Fraction
from math import factorial, lcm

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
BASE, COPIES = 9, 6
PLACES = BASE * COPIES
BLOCK = 600        # products in a block of terms
TESTS = 32000      # inequalities for slopes in a file
# name: (n0, d, number of names) for n = n0 + d t rows
SIZES = {"Rows4": (4, 0, 4), "Rows5": (5, 0, 5), "Rows6": (6, 0, 6), "Rows7": (7, 0, 7),
         "Rows8": (8, 0, 8), "Rows9": (9, 0, 9), "Rows10": (10, 1, 8), "Rows28": (28, 1, 8)}
N0 = D = K = None  # the size in use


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


def falling(m, a):
    for r in range(m):
        a = cmul(minus(r), a)
    return a


def trim(a):
    while a and a[-1] == 0:
        a = a[:-1]
    return a


def reduce(m, a):
    """The quotient of a by n (n - 1) ... (n - m + 1)."""
    a = trim(a)
    for r in range(m):
        if D == 0:
            assert all(x % (N0 - r) == 0 for x in a)
            a = [x // (N0 - r) for x in a]
            continue
        q, rest = [], 0
        for x in reversed(a):                   # division by t + (N0 - r)
            q.append(rest)
            rest = x - rest * (N0 - r)
        assert rest == 0
        a = q[:0:-1]
    return trim(a)


def smul(a, p):
    return [(cmul(a, c), e) for c, e in p]


def times(e, p):
    return [(c, [e] + f) for c, f in p]


def joins(r, k, a, p):
    out = []
    for b in range(r):
        if b != a % BASE:
            out += times((a, BASE * k + b), p)
    return out + (smul(minus(r), times((a, BASE * k + r), p)) if r < K else [])


def following(r):
    return r + 1 if r < K else r


def hits(r, p):
    out = [s for a in range(r) for s in joins(r, 0, a, p)]
    return out + (smul(minus(r), joins(r + 1, 0, r, p)) if r < K else [])


def term(t, scale):
    seen, at = {}, []
    for r in t["rows"]:
        k = seen[r] = seen.get(r, -1) + 1
        at.append(BASE * k + r)
    pairs = {x: [(at[f[1]], at[f[2]]) for f in t["factors"] if f[0] == x] for x in "cd"}
    slack = [at[f[1]] for f in t["factors"] if f[0] == "s"]
    coeff = [c * scale / 2 ** len(slack) for c in t["coeff"]]
    assert all(c.denominator == 1 and c >= 0 for c in coeff)
    return max(t["rows"]) + 1, max(seen.values()) + 1, pairs["c"], pairs["d"], slack, trim([
        int(c) for c in coeff])


def term_poly(t):
    rows, copies, base, none, slack, coeff = t
    p = [([1], base)]
    for e in reversed(none):
        p = p + smul([-1], times(e, p))
    r = rows
    for i, a in enumerate(slack):
        p = p + smul([-2], joins(r, copies + i, a, p))
        r = following(r)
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
        mates = {p: [q for q in used if q != p and q % BASE == p % BASE] for p in used}

        def refine(col):
            while True:
                key = {p: (col[p], sorted(col[q] for q in near[p]), sorted(col[q] for q in mates[p]))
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
                r = names.setdefault(p % BASE, len(names))
                to[p] = BASE * copies[r] + r
                copies[r] += 1
            return tuple(sorted(tuple(sorted((to[a], to[b]))) for a, b in es)), to, names

        key, to, names = search({p: 0 for p in used}) if used else ((), {}, {})
        rest = iter(r for r in range(K) if r not in names.values())
        full = list(range(PLACES))
        for r in range(K):
            s = names[r] if r in names else next(rest)
            free = iter(p for p in range(s, PLACES, BASE) if p not in to.values())
            for p in range(r, PLACES, BASE):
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
        m = len({p % BASE for e in key for p in e})
        out.append((m, reduce(m, c), list(key)))
    return out


def unbuild(l):
    return [(falling(m, a), e) for m, a, e in l]


# ----- output -----
def seq(items, indent=4):
    lines, line = [], ""
    for i, x in enumerate(items):
        x += "," if i + 1 < len(items) else ""
        if line and indent + len(line) + 1 + len(x) > 97:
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


def show_poly(l, indent=4):
    return seq([f"({m}, {coeffs(a)}, {e})" for m, a, e in l], indent)


def word(p):
    """The proof that the products of p cancel: permutations and their numbers."""
    total, perms, w = {}, {}, []
    for c, es in p:
        key, full = canonical(es)
        total[key] = cadd(total.get(key, []), c)
        w.append(perms.setdefault(full, len(perms)))
    assert not any(any(c) for c in total.values()), "the identity fails"
    show = [f"({hex(digits(x))}, {hex(digits(inverse(x)))})" for x in perms]
    return len(perms), show, [str(i) for i in w]


def show_word(perms, w):
    return f"""/-- Permutations of the places, with their inverses. -/
def perms : List (Nat × Nat) := [
    {seq(perms)}]

/-- The numbers of the permutations for all products. -/
def word : List Nat := [
    {seq(w)}]
"""


def read(name):
    """The coefficients of phi and of the terms as lists of fractions."""
    data = json.load(open(f"{ROOT}/certificates/{name.lower()}.json"))
    d = int(data.get("denominator", 1))

    def coeff(c):
        return [Fraction(x) / d for x in (c if isinstance(c, list) else [c])]

    terms = [dict(t, coeff=coeff(t["coeff"])) for t in data["terms"]]
    if name == "Rows28":
        return None, terms
    phi = {}
    for x in data["phi"]:
        phi[x["r"], x["j"]] = [c / 2 ** x["j"] / factorial(x["r"]) for c in coeff(x["coeff"])]
    return phi, terms


def large():
    """The function phi for n >= 28: the product of n - H, n - 1 - H, n - 2 - H and n - 3 - H, minus
    n (n - 2 H)^2 sum_i h_i (h_i - 1) / 4."""
    n = [28, 1]

    def poly(*cs):                              # a polynomial in n
        out = []
        for c in cs:
            out = cadd(cmul(n, out), [Fraction(c)])
        return out

    return {(0, 0): poly(1, -6, 11, -6, 0), (0, 1): poly(-4, 18, -22, 6), (0, 2): poly(6, -18, 11),
            (0, 3): poly(-4, 6), (0, 4): poly(1),
            (2, 0): poly(Fraction(-1, 4), 0, 0, 0), (2, 1): poly(1, 0, 0), (2, 2): poly(-1, 0)}


def write(case, name, title, body, imports):
    head = "\n".join(f"public import {i}" for i in imports)
    os.makedirs(f"{ROOT}/ClearSets/FourRows/{case}", exist_ok=True)
    with open(f"{ROOT}/ClearSets/FourRows/{case}/{name}.lean", "w") as f:
        f.write(f"""module

{head}

/-!
# {title}

Written by `scripts/generate.py` from `certificates/{case.lower()}.json`.
-/

@[expose] public section

namespace ClearSets.FourRows.{case}{"." + name if name.startswith("Block") else ""}

{body}
end ClearSets.FourRows.{case}{"." + name if name.startswith("Block") else ""}
""")


def steps(r, p, count):
    """The products of p with the powers of H, and the text of the steps."""
    polys, out = [p], []
    for _ in range(count):
        q = hits(r, p)
        total = build(collect(q))
        n, perms, w = word(q + smul([-1], unbuild(total)))
        out.append(f"""⟨.build size [
        {show_poly(total, 8)}], [
        {seq(perms, 8)}], [
        {seq(w, 8)}]⟩""")
        p = unbuild(total)
        polys.append(p)
        r = following(following(r))
    return polys, "[" + ",\n    ".join(out) + "]"


def combine(coeffs, polys):
    return [s for a, p in zip(coeffs, polys) for s in smul(a, p)]


def slope(low, high):
    """The integer with the least absolute value from low to high, or None."""
    a = None if low is None else -(-low.numerator // low.denominator)
    b = None if high is None else high.numerator // high.denominator
    if a is not None and b is not None and a > b:
        return None
    if a is not None and a > 0:
        return a
    return b if b is not None and b < 0 else 0


def slopes(n, base, stars, c):
    """The factor q and the slopes for n rows. The numbers base[j] are the coefficients of H^j, and
    stars[r - 2][j] those of H^j sum_i h_i (h_i - 1) ... (h_i - r + 1). The bound is c (u)_4."""
    def fall(x, r):
        out = 1
        for i in range(r):
            out *= x - i
        return out

    rows = []
    for k in range(1, n + 1):
        row = []
        for h in range((k + 1) // 2, k * (k - 1) // 2 + 1):
            star = [sum(a * (2 * h) ** j for j, a in enumerate(s)) for s in stars]
            most = c * fall(n - k, 4) - sum(a * (2 * h) ** j for j, a in enumerate(base))
            low = high = None
            for x in range(1, k):
                room = most - k * sum(g * fall(x, r + 2) for r, g in enumerate(star))
                m = 2 * h - k * x              # the slope p has p m <= room
                if m == 0:
                    assert room >= 0
                else:
                    v = Fraction(room, m * c)
                    if m > 0:
                        high = v if high is None else min(high, v)
                    else:
                        low = v if low is None else max(low, v)
            row.append((low, high))
        rows.append(row)
    for q in range(1, 100):
        out = [[slope(low and low * q, high and high * q) for low, high in row] for row in rows]
        if all(p is not None for row in out for p in row):
            return q, out
    raise ValueError("no slopes")


def main(case):
    global N0, D, K
    N0, D, K = SIZES[case]
    memo.clear()
    phi, raw = read(case)
    if case == "Rows28":
        phi = large()
    values = [c for a in phi.values() for c in a]
    values += [c / 2 ** sum(f[0] == "s" for f in t["factors"]) for t in raw for c in t["coeff"]]
    C = lcm(*((16 * c).denominator for c in values))
    rows = f"{N0} rows" if D == 0 else f"at least {N0} rows"

    # phi, multiplied by 16 C, and the goal
    def part(r):
        js = [j for i, j in phi if i == r and any(phi[r, j])]
        assert js, "a part of phi is missing"
        return [trim([int(16 * C * c) for c in phi.get((r, j), [])]) for j in range(max(js) + 1)]

    base = part(0)
    stars = [part(r) for r in range(2, max(r for r, _ in phi) + 1)]
    polys, base_steps = steps(0, [([1], [])], len(base) - 1)
    goal = combine(base, polys)
    star_steps = []
    for i, A in enumerate(stars):
        r = i + 2
        star = [(falling(r + 1, [1]), [(0, b) for b in range(1, r + 1)])]
        polys, text = steps(r + 1, star, len(A) - 1)
        goal += combine(A, polys)
        star_steps.append(text)
    goal += [(falling(4, [-C]), [])]

    def show(A, indent):
        return "[" + seq([coeffs(a) for a in A], indent) + "]"

    if case == "Rows28":
        define = "def phi : Phi := .smul factor .large"
    else:
        lists = ",\n      ".join(show(A, 6) for A in stars)
        define = f"""def phi : Phi where
  base := {show(base, 4)}
  stars := [
      {lists}]"""
    star_lists = ",\n    ".join(star_steps)
    write(case, "Goal", f"The goal for {rows}", f"""/-- The number of rows, and the number of names. -/
abbrev size : Size := ⟨{N0}, {D}, {K}⟩

/-- The factor of the goal. -/
def factor : Nat := {hex(C)}

/-- The polynomial in the numbers of conflicts. -/
{define}

/-- The powers of `H`. -/
def base : List Step := {base_steps}

/-- The products of the powers of `H` and the sums over the rows. -/
def stars : List (List Step) := [
    {star_lists}]

/-- The goal. -/
def goal : Poly := phi.goal size factor base stars

theorem valid : phi.valid size base stars = true := by decide +kernel

theorem low : goal.low {K} 1 = true := by decide +kernel
""", ["ClearSets.FourRows." + ("Large" if case == "Rows28" else "Slopes")])
    # blocks of terms with similar products
    terms = []
    for t in (term(t, 16 * C) for t in raw):
        p = term_poly(t)
        terms.append((sorted((canonical(e)[0] for _, e in p), key=lambda k: (-len(k), k)), t, p))
    terms.sort(key=lambda x: x[0])
    blocks, size = [[]], 0
    for x in terms:
        if blocks[-1] and size + len(x[2]) > BLOCK:
            blocks.append([])
            size = 0
        blocks[-1].append(x)
        size += len(x[2])
    sums = []
    for i, block in enumerate(blocks):
        products = [s for x in block for s in x[2]]
        total = build(collect(products))
        sums.append(total)
        n, perms, w = word(products + smul([-1], unbuild(total)))
        print(f"{case} Block{i}: {len(block)} terms, {len(products)} products, {len(total)} shapes, "
              f"{n} permutations")
        show_terms = [f"⟨{r}, {k}, {b}, {d}, {s},\n      {coeffs(c)}⟩"
                      for _, (r, k, b, d, s, c), _ in block]
        write(case, f"Block{i}", f"The certificate for {rows}, part {i}", f"""/-- The terms. -/
def terms : List Term := [
    {seq(show_terms)}]

/-- The sum of the terms. -/
def total : Poly := .build size [
    {show_poly(total)}]

{show_word(perms, w)}
set_option maxRecDepth 100000 in
theorem check : certifies size terms total perms word = true := by
  decide +kernel
""", [f"ClearSets.FourRows.{case}.Goal"])
    everything = [s for x in sums for s in unbuild(x)] + smul([-1], goal)
    n, perms, w = word(everything)
    print(f"{case} Sum: {len(goal)} products in the goal, {len(everything)} products, "
          f"{n} permutations")
    write(case, "Sum", f"The sum of the blocks for {rows}", f"""/-- The sums of the blocks. -/
def blocks : List Poly := [
    {seq([f"Block{i}.total" for i in range(len(sums))])}]

{show_word(perms, w)}
set_option maxRecDepth 100000 in
theorem sum : cancels {K} perms word (blocks.flatten ++ Poly.smul [-1] goal) = true := by
  decide +kernel

/-- Each block has been checked. -/
theorem checks : ∀ p ∈ blocks, ∃ terms perms word, certifies size terms p perms word = true := by
  simp only [blocks, List.forall_mem_cons]
  exact ⟨{seq([f"⟨_, _, _, Block{i}.check⟩" for i in range(len(sums))])}, by simp⟩
""", [f"ClearSets.FourRows.{case}.Block{i}" for i in range(len(sums))])
    if case == "Rows28":
        return
    # the slopes, in two parts if there are many
    files, size = [[]], 0

    def add(tests, text):
        nonlocal size
        if files[-1] and size + tests > TESTS:
            files.append([])
            size = 0
        size += tests
        files[-1].append(text)

    last = 27 if D else N0
    for n in range(N0, last + 1):
        def at(a):
            return sum(c * (n - N0) ** e for e, c in enumerate(a))
        q, out = slopes(n, [at(a) for a in base], [[at(a) for a in A] for A in stars], 16 * C)
        tests = [k * len(row) for k, row in enumerate(out)]
        print(f"{case} slopes for n = {n}: q = {q}, {sum(map(len, out))} pairs, "
              f"{sum(tests)} inequalities, largest {max(abs(p) for row in out for p in row)}")
        data = f"""(16 * factor) {q} (phi.base.map (Coeff.at {n - N0}))
    (phi.stars.map fun A ↦ A.map (Coeff.at {n - N0}))"""

        def define(name, about, rows):
            lists = ",\n    ".join("[" + seq([str(p) for p in row]) + "]" for row in rows)
            return f"""set_option maxRecDepth 100000 in
/-- {about} -/
def {name} : List (List Int) := [
    {lists}]

set_option maxRecDepth 100000 in
"""
        if sum(tests) <= TESTS:
            add(sum(tests), define(f"slopes{n}", f"The slopes for {n} rows.", out) + f"""\
theorem slopes{n}_valid : slopesValid {n} {data} slopes{n} = true := by
  decide +kernel
""")
            continue
        m = next(m for m in range(n) if 2 * sum(tests[:m]) >= sum(tests))
        add(sum(tests[:m]), define(f"first{n}", f"The slopes for {n} rows, at most {m} of them with "
                                   "conflicts.", out[:m]) + f"""\
theorem first{n}_valid : firstValid {n} {data} first{n} = true := by
  decide +kernel
""")
        add(sum(tests[m:]), define(f"rest{n}", f"The slopes for {n} rows, more than {m} of them with "
                                   "conflicts.", out[m:]) + f"""\
theorem rest{n}_valid : restValid {n} {data} {m + 1} rest{n} = true := by
  decide +kernel
""")
    for i, body in enumerate(files):
        write(case, f"Slopes{i}", f"The slopes for {rows}, part {i}", "\n".join(body),
              [f"ClearSets.FourRows.{case}.Goal"] + ["ClearSets.FourRows.Parts"] * (D > 0))


if __name__ == "__main__":
    for case in sys.argv[1:] or SIZES:
        main(case)
