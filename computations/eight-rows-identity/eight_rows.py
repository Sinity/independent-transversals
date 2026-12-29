"""Eight rows with restricted branching: the identity of Theorem 1.6, checked in exact integers.

eight_rows.json.gz holds a denominator D and positive integers b_H, one for every term H, with
    128 p - 1 = sum_H (b_H / D) T_H,      F - 2 = 256 p - 2 = 2 (128 p - 1).
A term is a list of labels, each written as
    row (one digit), number of factors (one digit), hexadecimal mask of the earlier labels it is adjacent to.
T_H is the mean, over a random placement of the rows and independent random labels, of
    1[the adjacencies between different rows are exactly those of H] * (product of the factors 1 - 2 m).

The check. Write 1 - c for a pair that must not be adjacent, and 1 - 2 m(x) = 1 - 2 sum_j E c(x, y_j) with a new
random label y_j in every other row j. Multiply out. Each side becomes a combination of means of products of
adjacencies. Such a mean depends only on the graph of the pairs in the product and on which labels share a row.
If a product forces branching labels that Theorem 1.6 excludes, it is 0 for all systems in the theorem.
The other products must have the same total coefficient on both sides.

Standard library only. About one minute. "python3 eight_rows.py mutate" changes one coefficient and must fail.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import gzip, json, sys

ROWS = 8

def read(text):
    labels = text.split()
    rows = tuple(int(x[0]) for x in labels)
    assert set(rows) == set(range(max(rows) + 1)) and max(rows) < ROWS
    marks = tuple(i for i, x in enumerate(labels) for _ in range(int(x[1])))
    edges = []
    for j, x in enumerate(labels):
        mask = int(x[2:], 16)
        assert 0 <= mask < 2 ** j
        for i in range(j):
            if mask >> i & 1:
                assert rows[i] != rows[j]
                edges.append((i, j))
    return rows, marks, tuple(edges)

def possible(rows, edges):
    """False only if the adjacencies cannot occur in a system of Theorem 1.6."""
    seen = [set() for _ in rows]
    for i, j in edges:
        seen[i].add(rows[j]); seen[j].add(rows[i])
    branching = {}
    for i, targets in enumerate(seen):
        if len(targets) > 1:
            branching.setdefault(rows[i], set()).add(frozenset(targets))
    if len(branching) <= 1:
        return True                      # case (a): one row, any destinations
    if len(branching) > 2 or any(len(t) != 1 for t in branching.values()):
        return False
    (x, (a,)), (y, (b,)) = branching.items()
    return len(a) == len(b) == 2 and y in a and x in b and not a & b      # case (b)

@lru_cache(maxsize=400000)
def kind(rows, edges):
    """A code of the graph. Equal codes give isomorphic graphs, so equal means."""
    degree = Counter(i for e in edges for i in e)
    size = Counter(rows[i] for i in degree)
    left, codes = set(degree), []
    while left:
        part = {min(left)}
        while True:
            more = part | {j for i in part for j in left
                           if rows[i] == rows[j] or (min(i, j), max(i, j)) in edges}
            if more == part:
                break
            part = more
        left -= part
        codes.append(code(rows, set(edges), degree, part))
    return tuple(sorted(codes))

def code(rows, edges, degree, part):
    """The least word of pair types over all orders of the rows, and of labels of equal degree in a row."""
    by_row = {}
    for i in part:
        by_row.setdefault(rows[i], {}).setdefault(degree[i], []).append(i)
    alike = {}
    for r, t in by_row.items():
        alike.setdefault(tuple(sorted((k, len(v)) for k, v in t.items())), []).append(r)
    def orders(group):
        for order in permutations(group):
            for blocks in product(*(permutations(by_row[r][k]) for r in order for k in sorted(by_row[r]))):
                yield sum(blocks, ())
    best = None
    for blocks in product(*(orders(alike[k]) for k in sorted(alike))):
        word = 0
        order = sum(blocks, ())
        for j, i in enumerate(order):
            for t in order[:j]:
                word = 3 * word + (2 if rows[i] == rows[t] else int((min(t, i), max(t, i)) in edges))
        best = word if best is None or word < best else best
    return len(part), best

def expand(rows, marks, edges, value, out):
    """Add value * T_H, multiplied out, to the accounts in out."""
    free = [(i, j) for i, j in combinations(range(len(rows)), 2) if rows[i] != rows[j] and (i, j) not in edges]
    def factors(rows, edges, k, a):
        if k == len(marks):
            out[kind(rows, tuple(sorted(edges)))] += a
            return
        factors(rows, edges, k + 1, a)
        i, new = marks[k], len(rows)
        used = max(rows) + 1
        for r in range(min(used + 1, ROWS)):
            if r != rows[i]:
                more = rows + (r,), edges + ((i, new),)
                if possible(*more):      # an unused row stands for all ROWS - used of them
                    factors(*more, k + 1, -2 * a * (ROWS - used if r == used else 1))
    def pairs(edges, start, a):
        factors(rows, edges, 0, a)
        for j in range(start, len(free)):
            more = edges + (free[j],)
            if possible(rows, more):
                pairs(more, j + 1, -a)
    if possible(rows, edges):
        pairs(edges, 0, value)

def main():
    data = json.loads(gzip.open(Path(__file__).with_name("eight_rows.json.gz")).read())
    den, terms = data["den"], data["positive"]
    if sys.argv[1:] == ["mutate"]:
        terms[next(iter(terms))] += 1
    out, cost, factors = Counter(), Counter(), Counter()
    for text, b in terms.items():
        rows, marks, edges = read(text)
        assert b > 0 and len(rows) + len(marks) <= ROWS
        assert len({rows[i] for i in marks}) == len(marks) <= 3      # factors in different rows
        assert not marks or max(rows) < 6                            # at most six rows in a term with factors
        cost[len(rows) + len(marks)] += 1; factors[len(marks)] += 1
        expand(rows, marks, edges, b, out)
    left = Counter()
    expand(tuple(range(ROWS)), (), (), 128 * den, left)              # 128 p, eight labels in different rows
    left[()] -= den
    out.subtract(left)
    bad = sum(v != 0 for v in out.values())
    print(len(terms), "terms by number of factors", dict(sorted(factors.items())), "| by cost", dict(sorted(cost.items())))
    print(len(out), "accounts,", bad, "not balanced; denominator with", den.bit_length(), "bits")
    wedge = terms["000 100 203"]                                     # one label adjacent to two labels in two rows
    assert 7 * 2 * wedge > 3 * 336 * den                             # F - 2 >= (3/7) U, Corollary 11.4
    beta = [b for t, b in terms.items() if profile(t) == (2, 2)]
    assert len(beta) == 1 and 2 * beta[0] == 1836 * den              # Theorem 11.5 with alpha = gamma = 0
    assert not [t for t in terms if profile(t) in ((1, 2), (4, 0))]
    assert bad == 0
    print("ALL OK")

def profile(text):
    """(marked labels, edges) for labels in different rows, edges disjoint, marked labels isolated, cost eight."""
    rows, marks, edges = read(text)
    ends = [i for e in edges for i in e]
    if len(set(rows)) == len(rows) and len(set(ends)) == len(ends) and len(set(marks)) == len(marks) \
            and not set(marks) & set(ends) and len(rows) + len(marks) == ROWS:
        return len(marks), len(edges)

if __name__ == "__main__":
    main()
