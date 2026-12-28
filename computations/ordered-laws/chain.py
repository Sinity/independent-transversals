"""The chain of splits G_n at degree two, its unique simultaneous law, and exact tests that no proper ordered block
structure exists. Rational arithmetic, standard library only. chain.py [largest n, default 7]"""
import sys
from fractions import Fraction as Fr
from collections import defaultdict
from itertools import combinations

def base():
    """Rows a0 a1 a2 o and b0 b1 b2 q. a_i conflicts with b_j for i != j. The law is forced (Section 4)."""
    rows = [['b0', 'b1', 'b2', 'q'], ['a0', 'a1', 'a2', 'o']]; law = {}
    edges = {frozenset((f'a{i}', f'b{j}')) for i in range(3) for j in range(3) if i != j}
    for i in range(3): law[f'b{i}', f'a{i}'] = Fr(1, 6); law['q', f'a{i}'] = Fr(1, 12); law[f'b{i}', 'o'] = Fr(1, 12)
    return rows, edges, law

def split(rows, edges, law, r, U, k):
    """Row r keeps U and gets l_k, l'_k. A new last row gets the rest and r_k, r'_k. Complete link between the fresh pairs."""
    W = [v for v in rows[r] if v not in U]; L = [f'l{k}', f"l{k}'"]; R = [f'r{k}', f"r{k}'"]
    rows = [list(x) for x in rows]; rows[r] = list(U) + L; rows.append(W + R)
    edges = edges | {frozenset((a, b)) for a in L for b in R}; out = {}
    for w, p in law.items():
        for i in (0, 1):
            if w[r] in U: out[w + (R[i],)] = p / 2
            else: out[w[:r] + (L[i],) + w[r + 1:] + (w[r],)] = p / 2
    return rows, edges, out

def chain(n):
    s = base()
    if n >= 3: s = split(*s, 1, ['a0', 'a1'], 1)                       # last row a2 o r1 r1'
    if n >= 4: s = split(*s, 2, ['a2', 'r1'], 2)                       # last row o r1' r2 r2'
    for k in range(3, n - 1): s = split(*s, k, [f"r{k-2}'", f'r{k-1}'], k)   # last row o r'_(k-1) r_k r'_k
    return s

def mean_square(law, A, T):
    a, b, s = defaultdict(Fr), defaultdict(Fr), defaultdict(Fr)
    for w, p in law.items(): h = tuple(w[i] for i in A); a[h] += p; b[h, tuple(w[i] for i in T)] += p
    for (h, _), x in b.items(): s[h] += x * x
    return max(4 ** len(T) * s[h] / a[h] ** 2 for h in s)

def valid_prefixes(law, n):
    out = []
    for k in range(1, n):
        for A in combinations(range(n), k):
            C = [i for i in range(n) if i not in A]
            if all(mean_square(law, A, T) <= 2 ** len(T) for m in range(len(C), 0, -1) for T in combinations(C, m)): out.append(A)
    return out

if __name__ == '__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    for n in range(2, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 8):
        rows, edges, law = chain(n); where = {v: i for i, r in enumerate(rows) for v in r}
        deg = defaultdict(int)
        for e in edges:
            a, b = e; assert where[a] != where[b]; deg[a] += 1; deg[b] += 1
        assert len(where) == 4 * n and max(deg.values()) == 2 and sum(law.values()) == 1
        assert all(w[i] in rows[i] for w in law for i in range(n))
        assert all(frozenset(p) not in edges for w in law for p in combinations(w, 2))
        worst = max(mean_square(law, (), S) / 2 ** len(S) for m in range(1, n + 1) for S in combinations(range(n), m))
        full = mean_square(law, (), tuple(range(n))) / 2 ** n
        assert worst == full == Fr(1, 2)
        assert not valid_prefixes(law, n)
        print(n, 'rows, words', len(law), 'worst and full collision', worst, 'valid proper prefixes', [], flush=True)
