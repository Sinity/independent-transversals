"""Statement (i) of Section 7 is false: for a tree of 1002 rows the sum of all Z_r is larger than
n^2 Z / 2. In exact fractions.

Use: python3 tree.py       (standard library only)

The tree is ../exactly-one-conflict/tree_1002.json; the weights there have sum 1 in every row.
"""
import json
import os
from fractions import Fraction as Q
from math import log2, prod

PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                    '..', 'exactly-one-conflict', 'tree_1002.json')


def main():
    with open(PATH) as file:
        data = json.load(file)
    rows = [[2 * Q(w) for w in row] for row in data['rows']]
    n = len(rows)
    partners = [{} for _ in rows]  # partners[i][j][a]: the labels of j in conflict with label a of i
    load = [[0] * len(row) for row in rows]
    for (i, a), (j, b) in data['conflicts']:
        partners[i].setdefault(j, {}).setdefault(a, set()).add(b)
        partners[j].setdefault(i, {}).setdefault(b, set()).add(a)
        load[i][a] += rows[j][b]
        load[j][b] += rows[i][a]
    assert all(sum(row) == 2 for row in rows) and max(max(x) for x in load) <= 1

    parent, order = {0: None}, [0]
    for i in order:
        for j in partners[i]:
            if j != parent[i]:
                assert j not in parent
                parent[j] = i
                order.append(j)
    assert len(order) == n

    # side[i, j][a]: the count for the part of the tree behind i, seen from j, with label a at i.
    side = {}

    def fits(i, j, b):
        """The count for the part behind i, seen from j, that fits label b of row j."""
        blocked = partners[j][i].get(b, ())
        return sum(w for a, w in enumerate(side[i, j]) if a not in blocked)

    def send(i, j):
        side[i, j] = [w * prod(fits(k, i, a) for k in partners[i] if k != j)
                      for a, w in enumerate(rows[i])]

    for i in reversed(order[1:]):
        send(i, parent[i])
    for i in order:
        for j in partners[i]:
            if j != parent[i]:
                send(i, j)
    totals = {sum(w * prod(fits(k, i, a) for k in partners[i]) for a, w in enumerate(rows[i]))
              for i in (0, order[n // 2], order[-1])}
    assert len(totals) == 1  # the same count from three rows
    count = totals.pop()
    parts = [prod(sum(side[k, i]) for k in partners[i]) for i in range(n)]

    factor = sum(parts) / (Q(n * n, 2) * count)
    first = sum(count / c for c in parts)
    log_count = log2(count.numerator) - log2(count.denominator)
    assert factor > 1 and sum(1 / c for c in parts) <= 1 and 2 <= first <= 2 * log_count
    print('%d rows, log2 Z = %.2f' % (n, log_count))
    print('sum of Z_r divided by n^2 Z / 2: %.4f' % factor)
    print('both inequalities hold; sum of Z / Z_r = %.2f, 2 log2 Z = %.2f' % (first, 2 * log_count))


if __name__ == '__main__':
    main()
