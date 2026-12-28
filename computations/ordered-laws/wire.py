"""Standalone exact check of family.json. Standard library only, shares no code with the rest of the engine.
Order law: rational law on legal words, uniform rows, conditional density at most 2 at every step.
No order law: prices c on labels with  sum c / 4 > max over processes, computed backwards. At a history the next label takes
probability at most 1/2 each, so the value is the mean of the two best continuations, and -infinity with fewer than two."""
import json, sys
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
NONE = None
def legal(p, w): return not any({u, v} <= set(w) for u, v in p['conflicts'])
def check(p):
    n = p['rows']; E = p['conflicts']; deg = {}
    assert all(u // 4 != v // 4 and 0 <= min(u, v) and max(u, v) < 4 * n for u, v in E) and len({tuple(sorted(e)) for e in E}) == len(E)
    for e in E:
        for v in e: deg[v] = deg.get(v, 0) + 1
    assert max(deg.values(), default=0) <= 2
    if p['verdict'] == 'law':
        P = {}
        for w, q in p['law']: P[tuple(w)] = P.get(tuple(w), 0) + F(q)
        assert sum(P.values()) == 1 and all(q >= 0 and len(w) == n and all(x // 4 == i for i, x in enumerate(w)) for w, q in P.items())
        assert all(legal(p, w) for w, q in P.items() if q)
        M = [{} for _ in range(n + 1)]
        for w, q in P.items():
            for k in range(n + 1): M[k][w[:k]] = M[k].get(w[:k], 0) + q
        for i in range(n):
            for x in range(4 * i, 4 * i + 4): assert sum(q for w, q in P.items() if w[i] == x) == F(1, 4)
        assert all(2 * q <= M[k - 1][w[:-1]] for k in range(1, n + 1) for w, q in M[k].items())
    else:
        c = p['prices']; assert len(c) == 4 * n and all(isinstance(z, int) for z in c)
        def value(h):
            k = len(h)
            if k == n: return F(0)
            v = [value(h + (x,)) for x in range(4 * k, 4 * k + 4) if legal(p, h + (x,))]
            v = sorted((c[x] + z for x, z in zip([x for x in range(4 * k, 4 * k + 4) if legal(p, h + (x,))], v) if z is not NONE), reverse=True)
            return F(v[0] + v[1], 2) if len(v) > 1 else NONE
        first = [(c[x], value((x,))) for x in range(4)]        # first row: every label has probability 1/4
        if all(z is not NONE for _, z in first): assert sum(a + z for a, z in first) < sum(c)      # else no process at all
    return p['verdict']
def drop(p, r): return sorted(sorted(v if v // 4 < r else v - 4 for v in e) for e in p['conflicts'] if r not in (e[0] // 4, e[1] // 4))
def wired(b, y, A, cut):
    a = A[0] // 4; mv = lambda v: v if v // 4 <= a else v + 4; z = 4 * (a + 1)
    keep = [e for e in b['conflicts'] if not (y in e and (set(e) & set(A)))]; assert len(keep) == len(b['conflicts']) - 2 and not any(set(e) & set(A) for e in keep)
    return sorted(sorted(e) for e in [[mv(u), mv(v)] for u, v in keep] + [[z + 2, mv(y)], [z + 3, mv(y)]] + ([] if cut else [[u, z + t] for u in A for t in (0, 1)]))
def kills(p):
    n = p['rows']; return max(sum(not legal(p, w + (x,)) for x in range(4 * k, 4 * k + 4)) for k in range(1, n)
                              for w in product(*[range(4 * i, 4 * i + 4) for i in range(k)]) if legal(p, w))
def saturated(p):
    nb = {}
    for u, v in p['conflicts']: nb.setdefault(u, set()).add(v); nb.setdefault(v, set()).add(u)
    T = lambda r: [set(t) for t in combinations(range(4 * r, 4 * r + 4), 3)]; full = lambda S, R: all(len(nb.get(v, ())) == 2 and nb[v] <= R for v in S)
    return any(full(S, R) and full(R, S) for a, b in combinations(range(p['rows']), 2) for S in T(a) for R in T(b))
if not __debug__: raise RuntimeError("Enable assertions")
J = json.load(open(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().with_name('family.json'))); b, y, A = J['base'], J['y'], J['A']
norm = lambda p: sorted(sorted(e) for e in p['conflicts'])
assert (b["rows"], y, A) == (4,8,[4,6]) and b["conflicts"]==[[1,11],[1,13],[2,7],[2,12],[3,7],[3,12],[4,8],[6,8],[9,15],[10,15],[11,13]]
assert check(b) == 'no' and [check(p) for p in J['drops']] == ['law'] * b['rows'] and check(J['fresh']) == 'law' and check(J['wired']) == 'no'
assert all(norm(p) == drop(b, r) and p['rows'] == b['rows'] - 1 for r, p in enumerate(J['drops']))
assert norm(J['fresh']) == wired(b, y, A, True) and norm(J['wired']) == wired(b, y, A, False) and J['wired']['rows'] == J['fresh']['rows'] == b['rows'] + 1
assert kills(b) <= 2 and kills(J['wired']) <= 2 and not saturated(b) and not saturated(J['wired'])
print('base of the infinite family verified exactly: refuted, all row deletions and the fresh-row case have laws, kill <= 2, no saturated pair')
