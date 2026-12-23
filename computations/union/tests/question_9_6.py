"""Test, in integers, of Question 9.6, a smaller cap on the union:
if |N(x) u N(y)| <= C <= r for all conflicts xy in n rows of r labels, are there at least prod_{j<n} (r - jC/n) independent transversals?
Random graphs to which no conflict can be added; half of them are grown from random classes.
Usage: python3 question_9_6.py [SECONDS] [SEED]. Standard library only."""
import random, sys, time
from fractions import Fraction
from math import prod

seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 60
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
LARGEST = {2: 8, 3: 7, 4: 6, 5: 5}


def graph(n, r, C):
    size = n * r
    nb = [0] * size
    pairs = [(a, b) for a in range(size) for b in range(a + 1, size) if a // r != b // r]
    random.shuffle(pairs)
    if random.random() < .5:
        classes = [random.randrange(r) for _ in range(size)]
        pairs.sort(key=lambda e: classes[e[0]] != classes[e[1]])
    for a, b in pairs:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
        if any(nb[z] >> x & 1 and (nb[z] | nb[x]).bit_count() > C for z in (a, b) for x in range(size)):
            nb[a] ^= 1 << b
            nb[b] ^= 1 << a
    return nb


def count(n, r, nb, row=0, blocked=0):
    if row == n:
        return 1
    return sum(count(n, r, nb, row + 1, blocked | nb[v]) for v in range(row * r, row * r + r) if not blocked >> v & 1)


stats = {}
start = time.time()
while time.time() - start < seconds:
    n = random.randint(2, 5)
    r = random.randint(2, LARGEST[n])
    C = random.randint(2, r)
    nb = graph(n, r, C)
    cap = max((nb[a] | nb[b]).bit_count() for a in range(n * r) for b in range(n * r) if nb[a] >> b & 1)
    left, right = count(n, r, nb) * n ** n, prod(n * r - j * cap for j in range(n))
    s = stats.setdefault(n, [0, 0, 0, None])
    s[0] += 1
    s[1] += left == right
    s[2] += left < right
    if left != right:
        ratio = Fraction(left, right)
        s[3] = ratio if s[3] is None else min(s[3], ratio)
    if left < right:
        print('VIOLATION', n, r, cap, nb)
for n in sorted(stats):
    graphs, equal, bad, ratio = stats[n]
    print(f'n={n}: {graphs} graphs, equality in {equal}, violations {bad}, least other ratio {float(ratio):.4f}')
print('all:', sum(s[0] for s in stats.values()))
