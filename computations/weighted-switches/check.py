"""Inequality H2 is false: an exact check on a tree of 975 rows with d = 5.

Usage: python3 check.py [d a b c]     (default: 5 40 36 204; d >= 2)

The graph has 2d labels in each row, and each label has at most d neighbours. A chain of c + 1 rows
is joined completely half to half. At each of its two free halves hang d rows with parts of 1, d and
d - 1 labels: the part of 1 is joined to the free half, the part of d carries a chain of a rows and
the part of d - 1 a chain of b rows. So there are n = c + 1 + 2d(1 + a + b) rows.

A choice takes one label from every row. N0 and N1 count the choices with no conflict and with
exactly one, and S counts the triples (choice without conflict, row, label of this row with exactly
one neighbour in the choice). README.md explains why 2 d N1 > (n - 1) S refutes H2, and 2 N1 > n (n - 1) N0 a weaker inequality.
All numbers are integers, and only the standard library is used.
"""
import sys


def build(d, a, b, c):
    """The rows as a list; graph[r][x] is the set of the neighbours (s, y) of the label x of r."""
    graph = []

    def new():
        graph.append([set() for _ in range(2 * d)])
        return len(graph) - 1

    def join(r, part, s, other):
        for x in part:
            for y in other:
                graph[r][x].add((s, y))
                graph[s][y].add((r, x))

    first, second = range(d), range(d, 2 * d)

    def chain(r, part, length):
        for _ in range(length):
            s = new()
            join(r, part, s, first)
            r, part = s, second
        return r, part

    start = new()
    for r, part in ((start, first), chain(start, second, c)):
        for _ in range(d):
            s = new()
            join(r, part, s, range(1))
            chain(s, range(1, d + 1), a)
            chain(s, range(d + 1, 2 * d), b)
    return graph


def count(graph, d):
    """N0, N1 and S, by a recursion over the tree of rows."""
    n, labels = len(graph), range(2 * d)
    near = [sorted({s for x in labels for s, _ in graph[r][x]}) for r in range(n)]
    parent, order = [None] * n, [0]
    for r in order:
        for s in near[r]:
            if s != parent[r]:
                assert s != 0 and parent[s] is None, "the rows do not form a tree"
                parent[s] = r
                order.append(s)
    assert len(order) == n

    # table[s, r][y]: the choices in the part of the tree beyond s, seen from r, with the label y in
    # the row s: how many have no conflict, and how many have exactly one
    table = {}

    def combine(r, without):
        out = []
        for x in labels:
            none, one = 1, 0
            for s in near[r]:
                if s == without:
                    continue
                none_s = one_s = 0
                for y in labels:
                    if (s, y) in graph[r][x]:
                        one_s += table[s, r][y][0]
                    else:
                        none_s += table[s, r][y][0]
                        one_s += table[s, r][y][1]
                none, one = none * none_s, one * none_s + none * one_s
            out.append((none, one))
        return out

    for r in reversed(order[1:]):
        table[r, parent[r]] = combine(r, parent[r])
    for r in order:
        for s in near[r]:
            if s != parent[r]:
                table[r, s] = combine(r, s)
    total = combine(0, None)

    triples = 0
    for r in range(n):
        for x in labels:            # the label of the choice in the row r
            for y in labels:        # the label with exactly one neighbour in the choice
                none, one = 1, 0
                for s in near[r]:
                    hit = [0, 0]
                    for z in labels:
                        if (s, z) not in graph[r][x]:
                            hit[(s, z) in graph[r][y]] += table[s, r][z][0]
                    none, one = none * hit[0], one * hit[0] + none * hit[1]
                triples += one
    return sum(t[0] for t in total), sum(t[1] for t in total), triples


def main():
    d, a, b, c = map(int, sys.argv[1:5]) if len(sys.argv) > 1 else (5, 40, 36, 204)
    graph = build(d, a, b, c)
    n = len(graph)
    assert n == c + 1 + 2 * d * (1 + a + b)
    assert max(len(neighbours) for row in graph for neighbours in row) <= d
    n0, n1, s = count(graph, d)
    left, right = 2 * d * n1, (n - 1) * s
    print(f"n = {n}, d = {d}: 2 d N1 / ((n - 1) S) = {left * 10**6 // right / 10**6}")
    print("H2 is false for all small t" if left > right else "no violation at the lowest power of t")
    left, right = 2 * n1, n * (n - 1) * n0
    print(f"2 N1 / (n (n - 1) N0) = {left * 10**6 // right / 10**6:.6f}")
    print(f"the weaker inequality {'is false' if left > right else 'holds'} at the lowest power of t")
    print("N0 >= 2 d^n, as conjectured" if n0 >= 2 * d**n else "N0 < 2 d^n")


if __name__ == "__main__":
    main()
