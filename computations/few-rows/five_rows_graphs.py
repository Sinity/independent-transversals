"""The inequality of Step 1 for five rows (Section 2.2 of the note), for all 1,024 graphs on five points, in exact fractions.
Prints the number of violations and the graphs with equality that contain two edges with a common end."""
from fractions import Fraction as F
from itertools import combinations, permutations

POINTS = range(5)
PAIRS = list(combinations(POINTS, 2))
violations, equality = 0, {}
for mask in range(1 << len(PAIRS)):
    edges = [e for i, e in enumerate(PAIRS) if mask >> i & 1]
    present = set(edges)
    joined = lambda a, b: tuple(sorted((a, b))) in present
    h, M, W, J = len(edges), 0, 0, 0
    for a, b in combinations(edges, 2):
        if set(a) & set(b):
            W += 1
            J += tuple(sorted(set(POINTS) - set(a) - set(b))) in present
        else:
            M += 1
    L = sum(joined(k, i) and joined(i, j) and joined(j, l) for k, i, j, l in permutations(POINTS, 4)) // 2
    degrees = tuple(sorted(sum(v in e for e in edges) for v in POINTS))
    S = sum(d * (d - 1) * (d - 2) // 6 for d in degrees)
    right = 1 - h + M + F(2, 3) * (W - J) - F(L, 2) - F(S, 3)
    left = 1 if h == 0 else 0
    violations += right > left
    if right == left and W:
        triangle = any(joined(a, b) and joined(b, c) and joined(a, c) for a, b, c in combinations(POINTS, 3))
        key = (h, degrees, 'triangle' if triangle else 'no triangle')
        equality[key] = equality.get(key, 0) + 1
print('graphs', 1 << len(PAIRS), 'violations', violations)
for (h, degrees, kind), count in sorted(equality.items()):
    print('equality:', h, 'edges, degrees', degrees, kind, '-', count, 'graphs')
assert violations == 0 and [k for k in equality if k[2] == 'no triangle'] == [(3, (1, 1, 1, 1, 2), 'no triangle')]
