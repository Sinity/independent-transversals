"""Exact finite proof for Section 6.4, including every tie.

Here m is the cycle length c. Step 1 uses only b, L and cycle length,
Step 2 uses one matching per forest, Step 3 uses actual placements.
Bucket 64 stands for all lengths at least 64. Use Python without -O.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product

assert __debug__

even = lambda n: n + n % 2


def cycle_bound(b, L, m):
    """Sum of 1/Z_i over the rows of the cycle, by the tree inequality."""
    if m == 3:
        return Q(3, max(even(b + 2), 2 ** L))
    N = m + b - 1
    w = [1 / (Q(2) ** (L - t) * max(4, even(N) - 2 * (L - t))) for t in range(3)]
    best = 0
    for two in range(1 if L == 1 else min(L, m) + 1):
        one = min(2 * L - 2 * two, m - two)
        best = max(best, two * w[2] + one * w[1] + (m - two - one) * w[0])
    return best


def tail_bound(b, L, m):
    """Bounds cycle_bound for all lengths >= m."""
    c = 2 if L == 1 else 3 * L
    M = max(m, 5 + 2 * L - b)
    return Q(1, 2 ** L) * max(1, Q(M + c, M + b - 1 - 2 * L))


def long_cycles(b, L):
    """Upper bound over all m >= 4 with m + b >= 8."""
    start = max(4, 8 - b)
    return max([cycle_bound(b, L, m) for m in range(start, 64)] + [tail_bound(b, L, 64)])


def outside_list(b, L, lam):
    """Step 1: at most min(L, b/s) rows separate s rows from the cycle."""
    charges = []
    for s in range(1, b + 1):
        z = max((2 + lam * even(b - s)) * max(1, even(s - 1)), 2 ** (L - (s == 1)))
        charges += [Q(1, z)] * min(L, b // s)
    return sum(sorted(charges, reverse=True)[:b])


# A rooted tree is the sorted tuple of the trees at the children of its root. A forest is a sorted tuple of trees.
@cache
def trees(n, leaves):
    if n == 1:
        return ((),) if leaves == 1 else ()
    return tuple(forests(n - 1, leaves))


@cache
def forests(n, leaves):
    if n == 0:
        return ((),) if leaves == 0 else ()
    out = set()
    for s in range(1, n + 1):
        for l in range(1, leaves + 1):
            for t in trees(s, l):
                for f in forests(n - s, leaves - l):
                    out.add(tuple(sorted((t,) + f)))
    return tuple(sorted(out))


def table(forest):
    """Vertices in the order of a search from the roots: parent, or None at a root."""
    parent = []

    def visit(tree, p):
        v = len(parent)
        parent.append(p)
        for child in tree:
            visit(child, v)
    for tree in forest:
        visit(tree, None)
    return parent


def matchings(edges):
    if not edges:
        yield ()
        return
    (u, v), rest = edges[0], edges[1:]
    yield from matchings(rest)
    for M in matchings([e for e in rest if not {u, v} & set(e)]):
        yield ((u, v),) + M


def outside_exact(parent, lam):
    """Step 2: the maximum over the matchings of the sum of 1/Z_v over the rows off the cycle."""
    b = len(parent)
    below = [{v} for v in range(b)]
    for v in reversed(range(b)):
        if parent[v] is not None:
            below[parent[v]] |= below[v]
    children = [[c for c in range(b) if parent[c] == v] for v in range(b)]
    edges = [(parent[v], v) for v in range(b) if parent[v] is not None]
    parts = []
    for v in range(b):
        old = set(range(b)) - below[v]
        roots = sum(parent[u] is None for u in old)
        parts.append((old, Q(1, 5) if lam < 1 and roots > 1 else 0, [below[c] for c in children[v]]))
    best = 0
    for M in matchings(edges):
        inside = lambda S: 2 * sum(u in S and v in S for u, v in M)
        total = 0
        for old, bonus, trees_below in parts:
            z = 2 + lam * (2 * len(old) - inside(old)) + bonus
            for S in trees_below:
                z *= 2 * len(S) - inside(S)
            total += 1 / z
        best = max(best, total)
    return best


def tree_count(n, leaves):
    """The tree inequality for n rows, with link mass at most 2 floor(n/2)."""
    return 2 if n <= 2 else 2 ** (leaves - 2) * max(4, even(n) - 2 * (leaves - 2))


def placed(parent, m):
    """Step 3: the maximum over all attachments of the sum over the cycle, from the components that remain."""
    b, roots = len(parent), [v for v, p in enumerate(parent) if p is None]
    degree = [1 + parent.count(v) for v in range(b)]
    trees_ = []
    for r in roots:
        S = {r}
        for v in range(b):
            if parent[v] in S:
                S.add(v)
        # as a component of its own the root has lost one neighbour
        own = sum(degree[v] - (v == r) == 1 for v in S)
        trees_.append((len(S), own, sum(degree[v] == 1 for v in S)))
    best = 0
    for rest in product(range(m), repeat=len(roots) - 1):
        place = (0,) + rest
        total = 0
        for i in range(m):
            z = 1
            for p, (size, own, _) in zip(place, trees_):
                if p == i:
                    z *= tree_count(size, own)
            size = m - 1 + sum(t[0] for p, t in zip(place, trees_) if p != i)
            leaves = sum(t[2] for p, t in zip(place, trees_) if p != i)
            leaves += sum((i + d) % m not in place for d in (1, -1))
            total += Q(1, z * tree_count(size, leaves))
        best = max(best, total)
    return best


def main():
    seen = Counter()
    upper = {True: Q(), False: Q()}
    ties = set()
    for b in range(3, 128):
        for L in range(1, min(b, 7) + 1):
            if L == 1 and b <= 4:
                seen['paths'] += 1
                continue
            kinds = [(Q(1), long_cycles(b, L))]
            if b >= 5:
                kinds.append((Q(3, 4), cycle_bound(b, L, 3)))
            for lam, cycle in kinds:
                tri = lam < 1
                if outside_list(b, L, lam) + cycle < 1:
                    seen['step 1'] += 1
                    continue
                assert b <= 11
                left = []
                for f in forests(b, L):
                    seen['forests'] += 1
                    parent = table(f)
                    out = outside_exact(parent, lam)
                    if out + cycle >= 1:
                        left.append((parent, out))
                if not left:
                    seen['step 2'] += 1
                    continue
                seen['step 3'] += 1
                seen['remaining'] += len(left)
                for parent, out in left:
                    if not tri and out + tail_bound(b, L, 64) >= 1:
                        # (6.6) gives (m+2)/(2(m+3)) < 1/2 for every finite m.
                        assert (b, L, out) == (6, 1, Q(1, 2))
                        seen['limit'] += 1
                    for m in ([3] if tri else range(max(4, 8-b), 64)):
                        if out + cycle_bound(b, L, m) < 1:
                            continue
                        assert m <= 6 and L <= 3 and b <= 8
                        seen['placed'] += 1
                        inside = placed(parent, m)
                        upper[tri] = max(upper[tri], out + inside)
                        assert out + inside <= 1
                        if out + inside == 1:
                            roots = [i for i, p in enumerate(parent) if p is None]
                            assert all(p is None or p in roots for p in parent)
                            blocks = tuple(sorted(1 + parent.count(i) for i in roots))
                            ties.add((b, L, m, blocks, out, inside))
    assert ties == {(3, 2, 6, (1, 2), Q(13, 24), Q(11, 24)),
                    (4, 2, 5, (2, 2), Q(7, 12), Q(5, 12))}
    print(dict(seen))
    print("Placement maxima (triangle, longer cycle)", upper[True], upper[False])
    for row in sorted(ties):
        print("Tie (b, L, c, sizes, outside, cycle)", *row)
    print("ALL OK")


if __name__ == '__main__':
    main()
