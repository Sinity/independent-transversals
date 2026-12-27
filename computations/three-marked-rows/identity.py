"""The 19-term identity for eight rows of half-row matchings, Theorem 1.2.

identity.txt has one term per line: a coefficient and blocks in disjoint rows.

  Cj  a ring of j rows: consecutive rows are joined by a conflict
  Pj  a path of j rows, and one more draw with a factor in the first row
  Lj  a path of j rows
  U   a single draw

The two ends of consecutive conflicts are different draws, also in the same row. All other pairs of
draws are not in conflict. The sum runs over the placements of the blocks in the rows, divided by the
symmetries of a block (2j for Cj, 2 for Lj) and by the orders of equal blocks. A label has mass 1/d,
and the factor is 1 - degree / d. The program goes through all 75 half-row matchings with eight rows
and counts both sides from the definitions. Standard library only.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path


def types(n, lo=1):
    """All path and cycle multisets. A negative size denotes a cycle."""
    if not n:
        yield ()
    for i in range(lo, n + 1):
        for tail in types(n - i, i):
            yield (i,) + tail
            if i >= 2 and (not tail or tail[0] != i):
                yield (-i,) + tail


def matching(h):
    ed = []
    off = 0
    for size in h:
        k = abs(size)
        for j in range(k if size < 0 else k - 1):
            ed.append((2 * (off + j) + 1, 2 * (off + (j + 1) % k)))
        off += k
    return ed


def template(name):
    """Ordered formal row pairs for required links, and symmetry divisor."""
    if name == "U":
        return 1, (), 1
    j = int(name[1:])
    kind = name[0]
    assert kind in "CPL" and j >= (1 if kind == "P" else 2)
    pairs = tuple((i, (i + 1) % j) for i in range(j if kind == "C" else j - 1))
    return j, pairs, {"C": 2 * j, "P": 1, "L": 2}[kind]


def read_identity():
    coeff = {}
    for line in Path(__file__).with_name("identity.txt").read_text().splitlines():
        c, *blocks = line.split()
        powers = sum(b[0] == "P" for b in blocks)
        cost = sum(
            2 * len(template(b)[1]) + 2 * (b[0] == "P") + (b == "U") for b in blocks
        )
        assert 0 < cost <= 8 and powers <= 3 and Q(c) > 0 and tuple(blocks) not in coeff
        coeff[tuple(blocks)] = Q(c)
    assert len(coeff) == 19
    return coeff


def evaluations(patterns, d, edges):
    """Sum injections and actual label choices. No path restrictions on host."""
    width = 2 * d
    rows = [range(i * width, (i + 1) * width) for i in range(8)]
    adj = [0] * (8 * width)
    link = defaultdict(list)
    for x, y in edges:
        assert 0 <= x < len(adj) and 0 <= y < len(adj) and x // width != y // width
        assert not adj[x] >> y & 1
        for a, b in ((x, y), (y, x)):
            adj[a] |= 1 << b
            link[a // width, b // width].append((a, b))
    slack = [d - a.bit_count() for a in adj]
    assert min(slack) >= 0

    def clean(x):
        return all(not (adj[a] >> b & 1) for a, b in combinations(x, 2))

    goal = Q(sum(clean(x) for x in product(*rows)), d**8) - 2

    @cache
    def placements(name):
        k, pairs, symmetry = template(name)
        anchor = name[0] == "P"
        cost = 2 * len(pairs) + (anchor or name == "U") + anchor
        out = Counter()
        for seq in permutations(range(8), k):
            choices = [link[seq[i], seq[j]] for i, j in pairs]
            if not all(choices):
                continue
            rmask = sum(1 << j for j in seq)
            for links in product(*choices):
                # Each chosen link prescribes one pair of adjacent slots.
                # Between different links (and to the anchor) require nonedges.
                used = blocked = 0
                for a, b in links:
                    bits = (1 << a) | (1 << b)
                    if bits & blocked:
                        break
                    used |= bits
                    blocked |= adj[a] | adj[b]
                else:
                    if anchor or name == "U":
                        for x in rows[seq[0]]:
                            w = slack[x] if anchor else 1
                            if w and not (blocked >> x & 1):
                                out[rmask, used | (1 << x), blocked | adj[x]] += w
                    else:
                        out[rmask, used, blocked] += 1
        return out, symmetry * d**cost

    @cache
    def count(blocks, occupied, blocked):
        if not blocks:
            return 1
        options, _ = placements(blocks[0])
        return sum(
            w * count(blocks[1:], occupied | r, blocked | ban)
            for (r, labels, ban), w in options.items()
            if not (r & occupied or labels & blocked)
        )

    totals = {}
    for blocks in patterns:
        divisor = prod(factorial(r) for r in Counter(blocks).values())
        divisor *= prod(placements(b)[1] for b in blocks)
        totals[blocks] = Q(count(blocks, 0, 0), divisor)
    return goal, totals


def evaluate(coeff, d, edges):
    goal, totals = evaluations(coeff, d, edges)
    return goal, sum(c * totals[blocks] for blocks, c in coeff.items())


def doubled_pair_ring():
    return [
        (2 * a + i, 2 * b + j)
        for a, b in matching((-2, -6))
        for i in range(2)
        for j in range(2)
    ]


def thinned():
    base = doubled_pair_ring()
    assert base[:2] == [(2, 4), (2, 5)]
    return base[2:]


def main():
    coeff = read_identity()
    hosts = list(types(8))
    assert len(hosts) == len(set(hosts)) == 75
    for h in hosts:
        goal, rhs = evaluate(coeff, 1, matching(h))
        assert goal == prod(2 if x < 0 else x + 1 for x in h) - 2
        assert goal == rhs, (h, goal, rhs)
    print("19 terms, equality for all", len(hosts), "half-row matchings with eight rows")
    unmarked = [b for b in coeff if all(x in ("P1", "U") for x in b)]
    assert unmarked == [("P1", "P1", "P1", "U", "U")]
    print("the only term without conflicts:", *unmarked[0])
    goal, rhs = evaluate(coeff, 2, doubled_pair_ring())
    assert goal == rhs == 2
    goal, rhs = evaluate(coeff, 2, thinned())
    assert (goal, rhs) == (3, Q(341, 112))
    print("after deleting two conflicts: F - 2 =", goal, "and the sum of the terms is", rhs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
