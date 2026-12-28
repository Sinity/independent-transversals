"""Write a certificate for weighted deletion counts of seven rows as Lean data.

    python3 SevenRows/generate.py ../computations/deletions/certificates/7-4100000.json SevenRows/Data

The rows have colors, and the certificate proves "sum of weight * Z_r >= target" for weights that
depend only on the color of the row. It uses patterns on six labels: the row of every label and the
set of all conflicts between them. Their probabilities are averaged over the permutations of the rows
that preserve the colors. The terms of the certificate, in units of 1 / denominator, are

  ["s", rows, conflicts, [x], v]      v > 0 times the pattern times 1 - 2 * conflict mass of x
  ["s", rows, conflicts, [x, y], v]   the same with two factors
  ["r", rows, conflicts, j, v]        v times the pattern on five labels, extended by a label in row
                                      j, minus the pattern extended by a label in row 0

where conflicts is a number whose bits belong to the pairs of labels in different rows. The Lean
data has one `Group` for every pattern on five labels. Terms with two factors are expanded for the
second factor first; they give the list `Pairs`. Adapted from
`lean-few-rows/scripts/generate_patterns.py`.
"""
import json
import os
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from textwrap import fill

WINDOW = 9      # 2 ** WINDOW keys in a leaf of a table
CHUNK = 40      # groups in a list
WORK = 7000     # patterns added in one theorem, where READ patterns read count as one more
READ = 100
HEAD = "module\n\n{}\n\n@[expose] public section\n\nnamespace SevenRows\n\n"


def edge(a, b):
    return (a, b) if a < b else (b, a)


COLORS = []         # the color of every row, set by `read`


@cache
def canonical(rows, conflicts):
    """The canonical rows and conflicts of a pattern, and the new number of every label."""
    k = len(rows)
    near = [[j for j in range(k) if edge(i, j) in conflicts] for i in range(k)]
    same = [[j for j in range(k) if rows[j] == rows[i]] for i in range(k)]
    colour, count = [(COLORS[rows[i]], -len(same[i]), len(near[i])) for i in range(k)], 0
    while True:
        rank = {c: i for i, c in enumerate(sorted(set(colour)))}
        colour = [rank[c] for c in colour]
        if len(rank) in (count, k):
            break
        count = len(rank)
        colour = [(colour[i], tuple(sorted(colour[j] for j in same[i])),
                   tuple(sorted(colour[j] for j in near[i]))) for i in range(k)]
    classes, inner = defaultdict(list), {}
    for row in dict.fromkeys(rows):
        labels = [i for i in range(k) if rows[i] == row]
        classes[COLORS[row], -len(labels), tuple(sorted(colour[i] for i in labels))].append(row)
        parts = [[i for i in labels if colour[i] == c] for c in sorted({colour[i] for i in labels})]
        inner[row] = [sum(map(list, p), []) for p in product(*map(list, map(permutations, parts)))]
    best = None
    for orders in product(*[list(permutations(classes[c])) for c in sorted(classes)]):
        order = [row for part in orders for row in part]
        for layout in product(*[inner[row] for row in order]):
            place = [0] * k
            for p, i in enumerate(sum(layout, [])):
                place[i] = p
            key = sum(1 << 8 * u + v for u, v in (edge(place[a], place[b]) for a, b in conflicts))
            if best is None or key < best[0]:
                new, taken = [], Counter()
                for row in order:
                    new.append(COLORS.index(COLORS[row]) + taken[COLORS[row]])
                    taken[COLORS[row]] += 1
                shape = tuple(r for r, row in zip(new, order) for _ in inner[row][0])
                best = key, tuple(place), shape
    _, place, shape = best
    return shape, frozenset(edge(place[a], place[b]) for a, b in conflicts), place


def subsets(labels):
    """All subsets; the first label is the highest binary digit of the number."""
    for z in range(1 << len(labels)):
        yield [x for t, x in enumerate(labels) if z >> len(labels) - 1 - t & 1]


class Group:
    """A pattern with a weight at every label and a base for every row of a new label."""

    def __init__(self, n, rows, conflicts, mark=0):
        self.rows, self.conflicts, self.mark = rows, conflicts, mark
        self.weight, self.base = [0] * len(rows), [0] * n
        self.special = False

    def extensions(self, n):
        """Row, extended rows and conflicts, coefficient, and number of the set of conflicts."""
        for j in range(n):
            others = [i for i, r in enumerate(self.rows) if r != j]
            for z, chosen in enumerate(subsets(others)):
                plus = max(self.base[j], 0) + sum(max(self.weight[i], 0) for i in chosen)
                minus = max(-self.base[j], 0) + sum(max(-self.weight[i], 0) for i in chosen)
                if plus != minus:
                    new = {(i, len(self.rows)) for i in chosen}
                    yield j, z, self.rows + (j,), self.conflicts | new, plus, minus

    def load(self, n):
        """The bound `Group.load` for the sum of all coefficients."""
        total = sum(map(abs, self.weight))
        return sum(2 ** len(self.rows) * (abs(b) + total) for b in self.base)


def read(file):
    """The groups of the certificate, with numbers in units of 1 / denominator."""
    with open(file) as f:
        data = json.load(f)
    COLORS[:] = [c for c, size in enumerate(data["groups"]) for _ in range(size)]
    n, groups, pairs = len(COLORS), {}, {}

    def edges(rows, number):
        different = [(i, j) for j in range(len(rows)) for i in range(j) if rows[i] != rows[j]]
        return frozenset(e for t, e in enumerate(different) if number >> t & 1)

    def reference(rows):
        return 0 if data["groups"][0] == 1 else rows[0]

    def locate(rows, conflicts):
        shape, new_conflicts, place = canonical(rows, conflicts)
        group = groups.setdefault((shape, new_conflicts), Group(n, shape, new_conflicts))
        new = {rows[i]: shape[place[i]] for i in range(len(rows))}

        def row(j):
            free = (r for r in range(n) if COLORS[r] == COLORS[j] and r not in shape)
            return new[j] if j in new else next(free)
        return group, place, row

    def add_slack(rows, conflicts, x, weight, special=False):
        group, place, row = locate(rows, conflicts)
        assert weight % 2 == 0
        group.weight[place[x]] += weight
        group.base[row(reference(rows))] -= weight // 2
        group.special |= special

    for kind, rows, number, where, v in data["terms"]:
        rows = tuple(rows)
        conflicts = edges(rows, number)
        if kind == "r":
            group, _, row = locate(rows, conflicts)
            group.base[row(where)] -= v
            group.base[row(0)] += v
            continue
        assert kind == "s" and v >= 0
        if v == 0:
            continue
        if len(where) == 1:
            add_slack(rows, conflicts, where[0], 2 * v)
            continue
        x, y = where
        pair = pairs.setdefault((rows, conflicts, x), Group(n, rows, conflicts, x + 1))
        pair.weight[y] += 4 * v
        pair.base[reference(rows)] -= 2 * v
    pairs = list(pairs.values())
    for pair in pairs:
        for _, _, rows, conflicts, plus, minus in pair.extensions(n):
            add_slack(rows, conflicts, pair.mark - 1, minus - plus, True)
    groups = [g for g in groups.values() if g.special or any(g.weight) or any(g.base)]
    groups.sort(key=lambda g: (not g.special, g.rows, len(g.conflicts), sorted(g.conflicts)))
    for group in groups + pairs:
        assert sum(group.weight) + 2 * sum(group.base) == 0
        assert group.special or min(group.weight) >= 0
    weights = [m // s for m, s in zip(data["mass"], data["groups"]) for _ in range(s)]
    return n, weights, data["target"], int(data["denominator"]), groups, pairs


def octal(digits):
    return sum(d << 3 * i for i, d in enumerate(digits))


def code(rows, conflicts, mark=0):
    """The number `key` of a pattern in Lean."""
    return sum(1 << 8 * a + b for a, b in conflicts) | octal(rows) << 48 | mark << 72


def relabel_text(n, source, target, place):
    k = len(source)
    edges = 0
    for b in range(k):
        for a in range(b):
            u, v = edge(place[a], place[b])
            edges |= 8 * u + v << 6 * (8 * a + b)
    row = [None] * n
    for i in range(k):
        assert row[source[i]] in (None, target[place[i]])
        row[source[i]] = target[place[i]]
    for r in range(n):
        if row[r] is None:
            row[r] = next(t for t in range(n) if t not in row and COLORS[t] == COLORS[r])
    inverse, row_inverse = [place.index(i) for i in range(k)], [row.index(i) for i in range(n)]
    return (f"⟨{octal(source)}, {octal(target) << 48}, {edges:#x}, {octal(place)}, "
            f"{octal(inverse)}, {octal(row)}, {octal(row_inverse)}⟩")


def tree(leaves):
    if len(leaves) == 1:
        return leaves[0]
    return f"(.node {tree(leaves[0::2])} {tree(leaves[1::2])})"


def table(depth, width, values):
    """A `Table Nat` with the values {position: number}, `width` bits each."""
    leaves = [0] * (1 << depth)
    for position, value in values.items():
        leaves[position % (1 << depth)] |= value << width * (position >> depth)
    return tree([f"(.leaf {leaf:#x})" if leaf else "(.leaf 0)" for leaf in leaves])


def depth_for(size):
    return max(0, (size - 1 >> WINDOW).bit_length())


class Level:
    """The extension of a list of groups by one label: keys, renumberings and coefficients."""

    def __init__(self, n, groups, numbers, keys):
        """`numbers` gives table and position of a pattern; `keys` is filled with the patterns."""
        self.relabels, self.entries, self.witness = {}, [], []
        for group in groups:
            entries, witness = [], [0] * n
            for j, z, rows, conflicts, plus, minus in group.extensions(n):
                shape, edges, place = canonical(rows, frozenset(conflicts))
                mark = place[group.mark - 1] + 1 if group.mark else 0
                s, position = numbers(shape, edges, mark)
                keys[s][position] = code(shape, edges, mark)
                r = self.relabels.setdefault((rows, shape, place), len(self.relabels))
                assert r < 1 << 16 and position < 1 << 16
                witness[j] |= (position | r << 16) << 32 * z
                entries.append((s, position, plus, minus))
            self.entries.append(entries)
            self.witness.append(witness)


def joined(names, separator, indent):
    """The names on lines of at most 100 characters; the caller has written the indent."""
    space = " " * indent
    return fill(separator.join(names), 100, initial_indent=space, subsequent_indent=space).lstrip()


def sign(x):
    return "true" if x < 0 else "false"


def group_text(group, tables, witness):
    labels = ", ".join(f"⟨{r}, {sign(w)}, {abs(w)}⟩" for r, w in zip(group.rows, group.weight))
    edges = ", ".join(str(6 * (8 * a + b)) for a, b in sorted(group.conflicts))
    bases = ", ".join(f"⟨{s}, {sign(b)}, {abs(b)}, {w:#x}⟩"
                      for s, b, w in zip(tables, group.base, witness))
    return f"⟨[{labels}], [{edges}], {group.mark}, [{bases}]⟩"


def main(source, target):
    rows, weights, bound, unit, groups, pairs = read(source)
    n, colors = rows - 1, octal(COLORS)     # n is the number of labels
    digits = "".join(map(str, weights))
    name, folder = f"w{digits}", os.path.join(target, f"W{digits}")
    os.makedirs(folder, exist_ok=True)
    for old in os.listdir(folder):
        os.remove(os.path.join(folder, old))

    def write(file, imports, body, path=folder, private=()):
        lines = "\n".join([f"public import {i}" for i in imports]
                          + [f"import {i}" for i in private])
        with open(os.path.join(path, file + ".lean"), "w") as f:
            f.write(HEAD.format(lines) + body.strip("\n") + "\n\nend SevenRows\n")

    here = f"SevenRows.Data.W{digits}."

    # one table for every distribution of n labels to rows; the numbers inside follow later
    shapes, order = {}, []

    def table_of(shape):
        return shapes.setdefault(shape, len(shapes))

    for group in groups:
        for j in range(rows):
            table_of(canonical(group.rows + (j,), frozenset())[0])
    last = [rows - 1 - COLORS[::-1].index(c) for c in COLORS]       # the last row of every color
    free, one = [tuple(j for j in range(rows) if j != r) for r in last], (0,) * n
    seen = [{} for _ in shapes]
    for group in groups:
        for _, _, new, conflicts, _, _ in group.extensions(rows):
            shape, edges, _ = canonical(new, frozenset(conflicts))
            part = seen[shapes[shape]]
            part.setdefault((shape, edges), len(part))
    for shape in [one] + free:
        assert canonical(shape, frozenset())[0] == shape
        table_of(shape)
        seen.extend({} for _ in range(len(shapes) - len(seen)))
        part = seen[shapes[shape]]
        part.setdefault((shape, frozenset()), len(part))
    depths = [depth_for(len(part)) for part in seen]

    def number(shape, edges, _mark):
        s = shapes[shape]
        c = seen[s][shape, edges]
        return s, c >> WINDOW | c % (1 << WINDOW) << depths[s]

    keys = [{} for _ in shapes]
    level = Level(rows, groups, number, keys)
    start = []
    amounts = [(one, 0, bound * unit)] + [(f, w * unit * 2 ** n, 0) for f, w in zip(free, weights)]
    for shape, plus, minus in amounts:
        s, position = number(shape, frozenset(), 0)
        keys[s][position] = code(shape, frozenset())
        start.append((s, position, code(shape, frozenset()), plus, minus))

    # the terms with two factors: patterns on n - 1 labels with one factor
    special = [g for g in groups if g.special]
    index = {(g.rows, g.conflicts): t for t, g in enumerate(special)}
    pair_keys = [{8 * t + x: code(g.rows, g.conflicts, x + 1)
                  for t, g in enumerate(special) for x in range(n - 1)}]
    pair_level = Level(rows, pairs, lambda shape, edges, mark:
                       (0, 8 * index[shape, edges] + mark - 1), pair_keys)
    pair_depth = depth_for(max(pair_keys[0]) + 1)

    bits = (sum(g.load(rows) for g in groups) + sum(e[3] + e[4] for e in start)).bit_length()
    pair_bits = (sum(g.load(rows) for g in pairs)
                 + sum(abs(w) for g in special for w in g.weight)).bit_length()

    def relabel_table(title, relabels, size):
        texts = [relabel_text(rows, *r) for r in relabels]
        depth = (len(texts) - 1).bit_length()
        texts += [texts[0]] * ((1 << depth) - len(texts))
        low = min(depth, 6)
        parts = [tree([f"(.leaf {t})" for t in texts[i::1 << low]]) for i in range(1 << low)]
        body = "".join(f"def {title}{i} : Table Relabel :=\n  {part}\n\n"
                       for i, part in enumerate(parts))
        body += f"def {title} : Table Relabel :=\n  "
        body += tree([f"{title}{i}" for i in range(1 << low)]) + "\n\n"
        return body + (f"theorem {title}_valid :\n    {title}.all (Relabel.valid {rows} {size} {colors}) "
                       "= true := by\n  decide +kernel\n\n")

    # the final check of the certificate, before anything is written
    rest = [Counter() for _ in shapes]
    for entries in level.entries:
        for s, position, plus, minus in entries:
            rest[s][position] += plus - minus
    for s, position, _, plus, minus in start:
        rest[s][position] += plus - minus
    assert min(min(r.values(), default=0) for r in rest) >= 0
    pair_rest = Counter({8 * t + x: w for t, g in enumerate(special)
                         for x, w in enumerate(g.weight)})
    for entries in pair_level.entries:
        for _, position, plus, minus in entries:
            pair_rest[position] += plus - minus
    assert min(pair_rest.values()) >= 0

    body = relabel_table(f"{name}Relabel", level.relabels, n)
    body += (f"def {name}Format : Format := ⟨{colors}, {n}, {bits}, {WINDOW}⟩\n\n"
             f"theorem {name}Format_good : {name}Format.Good {rows} {n - 1} {name}Relabel :=\n"
             f"  ⟨rfl, by decide, by decide, {name}Relabel_valid⟩\n\n")
    entries = ", ".join("⟨{}, {}, {}, {}, {}⟩".format(*e) for e in start)
    body += f"def {name}Start : List Extra :=\n  [{entries}]\n\n"
    for s, part in enumerate(keys):
        body += f"def {name}Keys{s} : Table Nat :=\n  {table(depths[s], 80, part)}\n\n"
    write("Tables", ["SevenRows.Bound"], body)

    # the groups in lists; special groups and others are not mixed
    lists, count = [], len(special)
    for a in list(range(0, count, CHUNK)) + list(range(count, len(groups), CHUNK)):
        lists.append(range(a, min(a + CHUNK, count if a < count else len(groups))))
    number_special = len([l for l in lists if l[0] < count])
    for i, part in enumerate(lists):
        texts = []
        for k in part:
            tables = [table_of(canonical(groups[k].rows + (j,), frozenset())[0])
                      for j in range(rows)]
            texts.append(group_text(groups[k], tables, level.witness[k]))
        body = f"def {name}Groups{i} : List Group :=\n  [" + ",\n   ".join(texts) + "]\n\n"
        test = "nonneg" if i >= number_special else "unmarked"
        what = "Group.nonneg" if i >= number_special else "(fun g ↦ Nat.beq g.mark 0)"
        body += (f"theorem {name}Groups{i}_valid :\n    {name}Groups{i}.all "
                 f"(Group.valid {rows} {n - 1} {len(shapes)}) = true := by\n  decide +kernel\n\n"
                 f"theorem {name}Groups{i}_{test} :\n    {name}Groups{i}.all {what} = true := by\n"
                 "  decide +kernel\n")
        write(f"Groups{i}", ["SevenRows.Checker"], body)

    def append(indices, indent=2):
        return joined([f"{name}Groups{i}" for i in indices], " ++ ", indent)

    def is_result(run, result):
        return f"    {result}.isResult ({run}) = true := by\n  decide +kernel\n\n"

    # the pieces: for every table the lists of groups one after the other
    pieces, tables_body, size, body = 0, "", 0, ""
    steps = []
    imports = {here + "Tables"}
    previous = None

    def flush():
        nonlocal pieces, size, body, imports, previous
        if previous is not None:
            imports.add(here + f"Piece{previous}")
        write(f"Piece{pieces}", sorted(imports), body)
        previous, pieces, size, body, imports = pieces, pieces + 1, 0, "", {here + "Tables"}

    for s in range(len(shapes)):
        total = Counter()

        def result(k):
            values = {p: v for p, v in total.items() if v}
            text = table(depths[s], 2 * bits, values)
            return f"def {name}Sum{s}_{k} : Table Nat :=\n  {text}\n\n"

        for t, position, _, plus, minus in start:
            if t == s:
                total[position] += plus + (minus << bits)
        body += result(0) + f"theorem {name}_start{s} :\n" + is_result(
            f"{name}Format.addKeys {name}Keys{s} {s} {name}Start {name}Keys{s}.zero",
            f"{name}Sum{s}_0")
        amounts = [sum(e[0] == s for k in part for e in level.entries[k]) for part in lists]
        ranges, a, amount, scan = [], 0, 0, 0
        for i, m in enumerate(amounts):
            entries = sum(len(level.entries[g]) for g in lists[i])
            if amount and amount + m + (scan + entries) // READ > WORK:
                ranges.append((a, i, amount, scan))
                a, amount, scan = i, 0, 0
            amount += m
            scan += entries
        ranges.append((a, len(lists), amount, scan))
        proof = f"  have h := Represents.start G (F := {name}Format) (K := {n}) {name}_start{s}\n"
        for k, (a, b, amount, scan) in enumerate(ranges, 1):
            work = amount + scan // READ
            if size and size + work > WORK:
                flush()
            for i in range(a, b):
                for g in lists[i]:
                    for t, position, plus, minus in level.entries[g]:
                        if t == s:
                            total[position] += plus + (minus << bits)
                imports.add(here + f"Groups{i}")
            body += result(k) + f"theorem {name}_step{s}_{k} :\n" + is_result(
                f"{name}Format.run {name}Relabel {name}Keys{s} {s}\n"
                f"        ({append(range(a, b), 8)})\n        {name}Sum{s}_{k - 1}",
                f"{name}Sum{s}_{k}")
            size += work
            steps.append(amount)
            valid = joined([f"{name}Groups{i}_valid" for i in range(a, b)], ", ", 6)
            if b - a > 1:
                valid = f"(by simp only [List.all_append, Bool.and_self,\n      {valid}])"
            proof += (f"  replace h := h.step G {name}Format_good hcol loop (S := {len(shapes)})\n"
                      f"    {valid}\n    {name}_step{s}_{k}\n")
        body += (f"theorem {name}_nonneg{s} :\n    {name}Format.nonneg {name}Sum{s}_{len(ranges)} "
                 "= true := by\n  decide +kernel\n\n")
        proof += ("  exact h.exists_lt (by decide +kernel) "
                  "(by simp only [groupPart_append, add_assoc])\n\n")
        tables_body += (f"theorem {name}_table{s} : ∃ b < 2 ^ {name}Format.bits,\n"
                        f"    Represents {name}Format.bits {name}Format.window (G.keyMean {n})\n"
                        f"      {name}Keys{s} {name}Sum{s}_{len(ranges)} b (extraPart G {n} {s} "
                        f"{name}Start +\n        groupPart G {n - 1} {s} ({name}Special ++ "
                        f"{name}Other)) := by\n  unfold {name}Special {name}Other\n{proof}")
    flush()

    # the terms with two factors
    pair_lists = [range(a, min(a + CHUNK, len(pairs))) for a in range(0, len(pairs), CHUNK)]
    for i, part in enumerate(pair_lists):
        texts = [group_text(pairs[k], [0] * rows, pair_level.witness[k]) for k in part]
        body = f"def {name}Pairs{i} : List Group :=\n  [" + ",\n   ".join(texts) + "]\n\n"
        for test, what in ("valid", f"(Group.valid {rows} {n - 2} 1)"), ("nonneg", "Group.nonneg"):
            body += (f"theorem {name}Pairs{i}_{test} : {name}Pairs{i}.all {what} = true := by\n"
                     "  decide +kernel\n\n")
        write(f"Pairs{i}", ["SevenRows.Checker"], body)
    body = relabel_table(f"{name}PairRelabel", pair_level.relabels, n - 1)
    body += (f"def {name}PairFormat : Format := ⟨{colors}, {n - 1}, {pair_bits}, {WINDOW}⟩\n\n"
             f"theorem {name}PairFormat_good :\n"
             f"    {name}PairFormat.Good {rows} {n - 2} {name}PairRelabel :=\n"
             f"  ⟨rfl, by decide, by decide, {name}PairRelabel_valid⟩\n\n"
             f"def {name}PairKeys : Table Nat :=\n  {table(pair_depth, 80, pair_keys[0])}\n\n"
             f"def {name}Special : List Group :=\n  {append(range(number_special))}\n\n")
    total = Counter()
    for t, g in enumerate(special):
        for x, w in enumerate(g.weight):
            total[8 * t + x] += max(w, 0) + (max(-w, 0) << pair_bits)

    def pair_sum(k):
        return (f"def {name}PairSum{k} : Table Nat :=\n  "
                f"{table(pair_depth, 2 * pair_bits, total)}\n\n")

    body += pair_sum(0) + f"theorem {name}_pairStart :\n" + is_result(
        f"{name}PairFormat.addKeys {name}PairKeys 0 (markedAll {name}Special 0)\n"
        f"        {name}PairKeys.zero", f"{name}PairSum0")
    write("PairTables", ["SevenRows.Bound"] + [here + f"Groups{i}" for i in range(number_special)],
          body)
    pair_ranges, a, amount = [], 0, 0
    for i, part in enumerate(pair_lists):
        m = sum(len(pair_level.entries[k]) for k in part)
        if amount and amount + m > WORK:
            pair_ranges.append((a, i))
            a, amount = i, 0
        amount += m
    pair_ranges.append((a, len(pair_lists)))
    pair_proof = ""
    for k, (a, b) in enumerate(pair_ranges, 1):
        for i in range(a, b):
            for g in pair_lists[i]:
                for _, position, plus, minus in pair_level.entries[g]:
                    total[position] += plus + (minus << pair_bits)
        names = joined([f"{name}Pairs{i}" for i in range(a, b)], " ++ ", 8)
        write(f"PairPiece{k}", [here + (f"PairPiece{k - 1}" if k > 1 else "PairTables")]
              + [here + f"Pairs{i}" for i in range(a, b)],
              pair_sum(k) + f"theorem {name}_pairStep{k} :\n" + is_result(
                  f"{name}PairFormat.run {name}PairRelabel {name}PairKeys 0\n"
                  f"        ({names})\n        {name}PairSum{k - 1}", f"{name}PairSum{k}"))
        valid = joined([f"{name}Pairs{i}_valid" for i in range(a, b)], ", ", 6)
        if b - a > 1:
            valid = f"(by simp only [List.all_append, Bool.and_self,\n      {valid}])"
        pair_proof += (f"  replace h := h.step G {name}PairFormat_good hcol loop (S := 1)\n"
                       f"    {valid}\n    {name}_pairStep{k}\n")
    indices = range(len(pair_lists))
    body = (f"def {name}Pairs : List Group :=\n  "
            + joined([f"{name}Pairs{i}" for i in indices], " ++ ", 2) + "\n\n")
    for test, what in ("valid", f"(Group.valid {rows} {n - 2} 1)"), ("nonneg", "Group.nonneg"):
        facts = joined([f"{name}Pairs{i}_{test}" for i in indices], ", ", 4)
        body += (f"theorem {name}Pairs_{test} : {name}Pairs.all {what} = true := by\n"
                 f"  simp only [{name}Pairs, List.all_append, Bool.and_self,\n    {facts}]\n\n")
    last_sum = f"{name}PairSum{len(pair_ranges)}"
    body += (f"theorem {name}_pairNonneg : {name}PairFormat.nonneg {last_sum} = true := by\n"
             "  decide +kernel\n")
    write("Pairs", [here + f"PairPiece{len(pair_ranges)}"] + [here + f"Pairs{i}" for i in indices],
          body)

    # the statement
    def all_lists(title, indices, test, what):
        facts = joined([f"{name}Groups{i}_{test}" for i in indices], ", ", 4)
        return (f"theorem {name}{title}_{test} : {name}{title}.all {what} = true := by\n"
                f"  simp only [{name}{title}, List.all_append, Bool.and_self,\n    {facts}]\n\n")

    first, others = range(number_special), range(number_special, len(lists))
    validity = f"(Group.valid {rows} {n - 1} {len(shapes)})"
    head = f"def {name}Other : List Group :=\n  {append(others)}\n\n"
    head += all_lists("Special", first, "valid", validity)
    head += all_lists("Special", first, "unmarked", "(fun g ↦ Nat.beq g.mark 0)")
    head += all_lists("Other", others, "valid", validity)
    head += all_lists("Other", others, "nonneg", "Group.nonneg")
    head += (f"section\n\nvariable {{V : Type*}} [Fintype V] (G : ConflictGraph V (Fin {rows}))\n"
             f"  (hcol : G.HasColors {colors}) (loop : ∀ u v, G.row u = G.row v → G.c u v = 0)\n\n"
             "include hcol loop\n\n")
    tail = f"""theorem {name}_special :
    0 ≤ ({name}Special.map fun g ↦ g.value G {n - 1}).sum := by
  have h := Represents.start G (F := {name}PairFormat) (K := {n - 1}) {name}_pairStart
{pair_proof}  have h' := h.nonneg (by decide +kernel) {name}_pairNonneg (G.keyMean_nonneg _)
  exact sum_value_nonneg G {name}Special_valid {name}Special_unmarked (by decide) (by decide)
    loop {name}Pairs_valid {name}Pairs_nonneg
    (by simpa only [{name}Pairs, groupPart_append, add_assoc] using h')

"""
    parts = "".join(f"  · obtain ⟨b, hb, h⟩ := {name}_table{s} G hcol loop\n"
                    f"    exact h.nonneg hb {name}_nonneg{s} (G.keyMean_nonneg _)\n"
                    for s in range(len(shapes)))
    first, *others_ = ["⟨{}, {}, {}, {}, {}⟩".format(*e) for e in start]
    tail += f"""/-- The certificate for the weights {digits}. -/
theorem {name}_tables :
    PatternTables G {n - 1} {len(shapes)} {name}Start {name}Special {name}Other := by
  refine ⟨by decide, loop, by unfold {name}Start; decide, {name}Special_valid, {name}Other_valid,
    {name}Other_nonneg, {name}_special G hcol loop, fun s hs ↦ ?_⟩
  interval_cases s
{parts}
end

/-- The weights of the rows. -/
def {name}Weight : Fin {rows} → ℕ := ![{", ".join(map(str, weights))}]

/-- The last row of every color. -/
def {name}Rep : Fin {rows} → Fin {rows} := ![{", ".join(map(str, last))}]

/-- The free patterns without one row. -/
def {name}Free : Fin {rows} → Extra :=
  ![{(", " + chr(10) + "    ").join(others_)}]

theorem {name}Weight_eq : ∀ r s : Fin {rows}, octal {colors} r = octal {colors} s →
    {name}Weight r = {name}Weight s := by decide

theorem {name}Rep_eq : ∀ r, octal {colors} ({name}Rep r) = octal {colors} r := by decide

theorem {name}Free_key : ∀ r, IsFreeKey {n} ({name}Rep r) ({name}Free r).key = true := by
  decide +kernel

theorem {name}Free_p : ∀ r, ({name}Free r).p = {unit * 2 ** n} * {name}Weight r := by
  decide +kernel

theorem {name}Free_q : ∀ r, ({name}Free r).q = 0 := by decide +kernel

open Finset in
open scoped Classical in
/-- The bound for the deletion counts with the weights {digits}. -/
theorem {name}_le {{R : Type*}} {{L : R → Type*}} [Fintype R] [∀ r, Fintype (L r)]
    {{G : SimpleGraph (Σ r, L r)}} {{m : (Σ r, L r) → ℝ}} (sys : IsSystem G m)
    (e : R ≃ Fin {rows}) :
    (({bound} : ℕ) : ℝ) ≤ ∑ r, ({name}Weight (e r) : ℝ) * count G m 0 (univ.erase r) :=
  le_sum_count sys e (by norm_num) rfl {name}Weight_eq {name}Rep_eq {name}Free_key {name}Free_p
    {name}Free_q (one := {first}) (g := {bound * unit}) ⟨rfl, rfl, rfl⟩ (by norm_num) (by norm_num)
    ({name}_tables (ofSystem sys e {colors}) (fun _ ↦ rfl) (ofSystem_loop sys e {colors}))
"""
    write(f"W{digits}", ["SevenRows.Bridge", here + f"Piece{pieces - 1}", here + "Pairs"]
          + [here + f"Groups{i}" for i in others], head + tables_body + tail, target,
          ["Mathlib.Tactic.IntervalCases"])
    print(f"weights {digits}: {len(groups)} groups ({len(special)} special), {len(pairs)} pairs, "
          f"{sum(map(len, keys))} patterns, {sum(steps)} steps in {len(steps)} parts of at most "
          f"{max(steps)}, {len(level.relabels)} + {len(pair_level.relabels)} renumberings, "
          f"{bits} and {pair_bits} bits, {pieces} pieces, "
          f"{sum(v == 0 for r in rest for v in r.values())} coefficients zero")


main(*sys.argv[1:])
