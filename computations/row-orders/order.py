#!/usr/bin/env python3
# Copyright 2026 Sinity
# SPDX-License-Identifier: Apache-2.0
"""Check the first-move table and both orders in 'When the next row depends on a coin'.
Run with Python 3.10 or later. No input files or third-party packages are needed.
"""

from collections import Counter
from itertools import product

PATH = "0101232012323130"
ROWS = range(4)
# Indices of path vertices, numbered by occurrence within each row.
WHERE = [[i for i, char in enumerate(PATH) if int(char) == r] for r in ROWS]
SPLITS = {"A": ("01", "23"), "B": ("02", "13"), "C": ("03", "12")}
PAIRS = tuple(pair for split in SPLITS.values() for pair in split)
BLANK = ("",) * 4
TABLE = (
    ("-", "123", "23", "-", "2", "-"),
    ("-", "-", "023", "-", "-", "023"),
    ("-", "-", "-", "13", "03", "1"),
    ("012", "-", "02", "-", "-", "-"),
)


def child(state, row, pair):
    return state[:row] + (pair,) + state[row + 1:]


def colourable(state):
    """Try both orientations of each retained pair. Only path edges remain to test."""
    edges = [(WHERE[r][int(p[0])], WHERE[r][int(p[1])]) for r, p in enumerate(state)]
    for colours in product((0, 1), repeat=4):
        value = {}
        for (u, v), bit in zip(edges, colours):
            value[u], value[v] = bit, 1 - bit
        if all(value[u] != value[u + 1] for u in value if u + 1 in value):
            return True
    return False


def solve():
    states = sorted(product(("",) + PAIRS, repeat=4), key=lambda s: s.count(""))
    wins, moves = {}, {}
    for state in states:
        if "" not in state:
            wins[state] = colourable(state)
            continue
        moves[state] = {
            (r, name)
            for r in ROWS if not state[r]
            for name, split in SPLITS.items()
            if all(wins[child(state, r, pair)] for pair in split)
        }
        wins[state] = bool(moves[state])
    for r in ROWS:
        line = []
        for pair in PAIRS:
            feasible = {k for k, _ in moves[child(BLANK, r, pair)]}
            line.append("".join(map(str, sorted(feasible))) or "-")
        print(r, *line)
        if tuple(line) != TABLE[r]:
            raise ValueError(f"Incorrect row {r} in the table")
    if moves[BLANK] != {(2, "C")}:
        raise ValueError("Unexpected first moves")
    return wins, moves


def strategy(bits):
    # At depth j use the j-bit prefix, read left to right as a binary integer.
    i, j, k, _ = bits
    order = "2013" if i == 0 else "2103"
    splits = "C" + "CB"[i] + "ACBA"[2*i+j] + "ABBAAABB"[4*i+2*j+k]
    return zip(map(int, order), splits, bits)


def check():
    if any(len(row) != 4 for row in WHERE) or any(x == y for x, y in zip(PATH, PATH[1:])):
        raise ValueError("Invalid path")
    wins, moves = solve()
    orders = Counter()
    for bits in product((0, 1), repeat=4):
        state, order = BLANK, ""
        for row, name, bit in strategy(bits):
            if (row, name) not in moves[state]:
                raise ValueError(f"Losing move for {bits}")
            state = child(state, row, SPLITS[name][bit])
            order += str(row)
        if "" in state or not wins[state]:
            raise ValueError(f"Bad leaf for {bits}")
        orders[order] += 1
    if orders != {"2013": 8, "2103": 8}:
        raise ValueError("Unexpected order counts")
    print(len(wins), "states checked. Tapes per order:", dict(orders))


if __name__ == "__main__":
    check()
