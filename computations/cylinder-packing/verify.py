"""Standalone four-row witnesses. Python 3.10+, no dependencies."""
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Enable assertions")

CASES = [
[["C010102 P121303232 P3",[20,22,24,27,40,44,45,97,98,104,109,113,114,123,125,133,134,136,140,172,187,189,191,194,198,203,210,211,214,215,243]],["C010102 P121303232 P3",2,62,[[3,1],[6,1],[11,1],[15,1],[18,1],[20,1],[33,1],[98,1],[130,1],[132,1],[275,1],[335,1],[363,1]],[[113,1],[114,1],[198,1],[214,1]]]],
[["C010102 P2323031213",[26,27,29,30,37,53,54,96,97,101,107,112,113,118,122,134,138,140,141,167,171,181,186,192,195,204,207,211,219,220,224]],["C010102 P2323031213",2,62,[[3,1],[9,1],[15,1],[18,1],[20,1],[91,1],[96,1],[101,1],[106,1],[121,1],[125,1],[162,1],[164,1],[362,1]],[[97,1],[113,1],[204,1],[220,1]]]],
[["C010101 C232323 C0213",[19,23,28,29,49,56,99,107,109,110,118,120,131,135,140,141,177,182,193,198,200,214,216,225]],["C010101 C232323 C0213",1,24,[[18,1],[20,1],[25,1],[98,1],[100,1],[105,1]],[]]]
]

def verify(record):
    (code, pack), (name, den, cost, proper, full) = record
    counts = [0]*4
    edges = []
    for part in code.split():
        path = []
        for r in map(int, part[1:]):
            path.append((r, counts[r]))
            counts[r] += 1
        if part[0] == 'C':
            path.append(path[0])
        edges.extend(zip(path, path[1:]))
    assert counts == [4]*4
    words = list(product(range(4), repeat=4))
    legal = {i for i,w in enumerate(words) if all(
        w[r]!=x or w[s]!=y for (r,x),(s,y) in edges)}
    P = set(pack)
    assert name == code and P <= legal and len(P)==len(pack)
    assert cost == den*len(P)
    hits, prices = [], []
    for k in range(1,5):
        for rows in combinations(range(4),k):
            for a in range(4**k):
                order = rows if k<4 else rows[::-1]
                H = {i for i in legal if sum(words[i][r]*4**j
                     for j,r in enumerate(order))==a}
                hits.append(H)
                prices.append(2**(4-k))
                assert len(H & P) <= prices[-1]
    cover = proper + [(len(hits)-len(words)+i,v) for i,v in full]
    assert all(v==1 for i,v in cover)
    assert sum(prices[i] for i,v in cover)==cost
    assert all(sum(w in hits[i] for i,v in cover)>=den for w in legal)
    print(code, len(legal), len(P), den)
    if den==1:
        return
    tight = {i for i,H in enumerate(hits) if len(H&P)==prices[i]}
    opts = {w:{i for i in tight if w in hits[i]} for w in legal-P}
    def possible(ws, chosen):
        if not ws:
            return True
        w = min(ws,key=lambda w:len(opts[w]))
        return any(possible(ws-hits[i],chosen|(P&hits[i]))
                   for i in opts[w] if not chosen & hits[i])
    core = set(opts)
    assert not possible(core,set())
    for w in sorted(core, key=lambda w:-len(opts[w])):
        if not possible(core-{w},set()):
            core.remove(w)
    print({w:sorted(opts[w]) for w in core})
    print({i:sorted(P&hits[i]) for w in core for i in opts[w]})

for case in CASES:
    verify(case)
