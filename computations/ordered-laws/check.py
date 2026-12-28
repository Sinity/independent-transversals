"""Small exact checks for the ordered-law paper. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations as choose, product
from pathlib import Path
import runpy
if not __debug__:
    raise RuntimeError("Enable assertions")

def pentagons():
    counts = Counter()
    for n in range(1,6):
        pairs = list(choose(range(n),2))
        for mask in range(1<<len(pairs)):
            edges = [set(e) for j,e in enumerate(pairs) if mask>>j&1]
            if any(sum(e<=set(t) for e in edges)==3 for t in choose(range(n),3)):
                continue
            counts["triangle free"] += 1
            if any(all(e & set(c) for e in edges) for c in choose(range(n),min(n,2))):
                continue
            assert n==5 and all(sum(x in e for e in edges)==2 for x in range(n))
            counts["pentagons"] += 1
            for k in (1,2):
                for last in choose(range(n),k):
                    if set(last) in edges:
                        continue
                    prev = sorted(set(range(n))-set(last))
                    price = [max(1,sum({x,y} in edges for y in last)) for x in prev]
                    assert sum(price)==4
                    for selection in product(range(2),repeat=len(prev)):
                        paid = sum(b*p for b,p in zip(selection,price))
                        old = {x for b,x in zip(selection,prev) if b}
                        hits = lambda s: any(e<=s for e in edges)
                        bill = 2 if hits(old) else sum(hits(old|{y}) for y in last)
                        assert bill<=paid
                        counts["histories"] += 1
    assert counts["pentagons"]==12
    print(dict(counts))

def prescribed():
    rows = [range(i,i+4) for i in range(0,16,4)]
    edges = [{0,8},{1,12},{4,12},{8,13},{5,13},{0,14}]
    assert max(Counter(v for e in edges for v in e).values())<=2
    legal = lambda w: not any(e<=set(w) for e in edges)
    for i,r in enumerate(rows):
        assert sum(max(e) in r for e in edges)<=5
        for w in product(*rows[:i]):
            if legal(w):
                assert sum(legal(w+(x,)) for x in r)>=2
    cycle = [0,4,8,1,5]
    law = Counter()
    for pick in [set()]+[{x,y} for x,y in zip(cycle,cycle[1:]+cycle[:1])]:
        choices = [(set(r)&pick) or (set(r)-set(cycle)) for r in rows[:3]]
        words = list(product(*choices))
        assert all(legal(w) for w in words)
        for w in words:
            law[w] += Q(1 if pick else 3,8*len(words))
    assert sum(law.values())==1
    values = []
    for k in (1,2,3):
        for S in choose(range(3),k):
            marginal = Counter()
            for w,p in law.items():
                marginal[tuple(w[i] for i in S)] += p
            values.append(2**k*sum(p*p for p in marginal.values()))
            assert 2**k*sum(p*p for p in marginal.values())<=Q(1,2)
    print("Normalized squared costs",values)
    bad = sum(p for w,p in law.items() if sum(legal(w+(x,)) for x in (12,13,14))==1)
    assert bad==Q(5,8)
    print("Prescribed prefix, probability of two hits:",bad)

pentagons()
prescribed()
for file in ("wire.py","check_wire.py","chain.py"):
    runpy.run_path(str(Path(__file__).with_name(file)),run_name="__main__")
