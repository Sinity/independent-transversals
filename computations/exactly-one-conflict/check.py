"""Checks the two trees of rows at the end of Section 8 of paper/rows-without-conflicts.tex.

Use: python3 check.py        (standard library only, less than a second)

A file has the weights of the labels of each row, and the conflicts as pairs of [row, label]. The
program verifies in exact fractions that the weights of each row are positive with sum 1, that every
load is at most 1/2, and that the rows form a tree. Then it computes the probability F0 of no
conflict, the probability F1 of exactly one conflict, and the probability Z that there is exactly
one conflict and that it is at row 0.
"""
import json
import os
from fractions import Fraction
from math import comb

HALF = Fraction(1, 2)


def read(name):
    folder = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(folder, name)) as file:
        data = json.load(file)
    rows = [[Fraction(w) for w in row] for row in data["rows"]]
    return rows, [(tuple(x), tuple(y)) for x, y in data["conflicts"]]


def check_system(rows, conflicts):
    """Verifies the conditions. Returns the parent of each row and the rows in order from row 0."""
    assert all(w > 0 for row in rows for w in row) and all(sum(row) == 1 for row in rows)
    assert len({frozenset(e) for e in conflicts}) == len(conflicts)
    load = {(i, a): 0 for i, row in enumerate(rows) for a in range(len(row))}
    neighbours = [set() for _ in rows]
    for (i, a), (j, b) in conflicts:
        assert i != j
        load[i, a] += rows[j][b]
        load[j, b] += rows[i][a]
        neighbours[i].add(j)
        neighbours[j].add(i)
    assert max(load.values()) <= HALF
    parent, order = {0: None}, [0]
    for i in order:
        for j in neighbours[i] - {parent[i]}:
            assert j not in parent
            parent[j] = i
            order.append(j)
    assert len(order) == len(rows)
    return parent, order


def probabilities(rows, conflicts, only_at_row_0=False):
    """The probabilities of no conflict and of exactly one conflict."""
    parent, order = check_system(rows, conflicts)
    pairs = {(x, y) for x, y in conflicts} | {(y, x) for x, y in conflicts}
    # For each label: the probabilities of zero and one conflict in the part of the tree below it.
    value = [[(w, Fraction(0)) for w in row] for row in rows]
    for i in reversed(order[1:]):
        p = parent[i]
        for a, (x0, x1) in enumerate(value[p]):
            y0 = y1 = Fraction(0)
            for b, (z0, z1) in enumerate(value[i]):
                if ((p, a), (i, b)) not in pairs:
                    y0 += z0
                    y1 += z1
                elif p == 0 or not only_at_row_0:
                    y1 += z0
            value[p][a] = x0 * y0, x0 * y1 + x1 * y0
        if only_at_row_0 and p != 0:
            value[p] = [(x0, Fraction(0)) for x0, _ in value[p]]
    return sum(x for x, _ in value[0]), sum(x for _, x in value[0])


rows, conflicts = read("tree_1002.json")
n = len(rows)
F0, F1 = probabilities(rows, conflicts)
assert n == 1002 and F1 > comb(n, 2) * F0
print(f"n = {n}: F1 / F0 = {float(F1 / F0):.4f} > {comb(n, 2)}, so (D) is false")

rows, conflicts = read("tree_360.json")
n = len(rows)
F0, Z = probabilities(rows, conflicts, only_at_row_0=True)
assert n == 360 and Z > (n - 1) * F0 and F0 == probabilities(rows, conflicts)[0]
print(f"n = {n}: Z / F0 = {float(Z / F0):.4f} > {n - 1}")
print("all assertions hold")
