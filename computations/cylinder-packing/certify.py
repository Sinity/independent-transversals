"""Finite max-packing/min-cover verification. Standard library only.
No solver outputs other than explicit sets are trusted. Never disable assertions.
"""
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product,combinations
import json
from descend import children, canon, size
from coverage import to_graph, audit
from audit import prepare

HERE=Path(__file__).parent
def records(name):
    with open(HERE/name) as f:
        for l in f: yield json.loads(l)
@lru_cache(None)
def tables(n):
    word=list(product(range(4),repeat=n))
    indices={}
    cost=[]
    for k in range(1,n+1):
        for S in combinations(range(n),k):
            for a in product(range(4),repeat=k):
                indices[S,a[::-1] if k<n else a]=len(cost)
                cost.append(2**(n-k))
    memberships=[]
    allowed=[0]*len(cost)
    conflict=defaultdict(int)
    for i,w in enumerate(word):
        hit=tuple(indices[S,tuple(w[j] for j in S)]
                  for k in range(1,n+1) for S in combinations(range(n),k))
        memberships.append(hit)
        for j in hit:allowed[j]|=1<<i
        for a,b in combinations([4*j+x for j,x in enumerate(w)],2):
            conflict[a,b]|=1<<i
            conflict[b,a]|=1<<i
    return cost,memberships,allowed,conflict

def certify(code,packing,cover):
    n=size(code)
    cost,hits,extends,edge=tables(n)
    legal=(1<<(4**n))-1
    for a,b in to_graph(code.split(),n)['edges']:legal &= ~edge[a,b]
    assert len(set(packing))==len(packing)
    counts=[0]*len(cost)
    for i in packing:
        assert type(i) is int and 0<=i<4**n and (legal>>i)&1
        for c in hits[i]:
            counts[c]+=1
            assert counts[c]<=cost[c]
    if cover is None:
        assert len(packing)==2**(n+1)
        return True
    key,h,k,cyl,full=cover
    assert key==code and type(h) is int and h>=1 and type(k) is int and k==h*len(packing) and len(packing)<2**(n+1)
    assert all(type(v) is int and v>0 for i,v in cyl+full)
    last=len(cost)-4**n
    assert all(type(i) is int and 0<=i<last for i,v in cyl)
    assert all(type(i) is int and 0<=i<4**n for i,v in full)
    coverids=cyl+[[i+last,v] for i,v in full]
    assert sum(cost[i]*v for i,v in coverids)==k
    if h==1:
        for i,v in coverids:legal&=~extends[i]
    else:
        while legal:
            b=legal&-legal
            assert sum(v for i,v in coverids if extends[i]&b)>=h
            legal-=b
    assert legal==0
    return False

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    banks=defaultdict(list)
    for code in (HERE/'graphs.txt').read_text().splitlines():
        banks[size(code)].append(code)
    assert set(banks)=={1,2,3,4}
    primal=dict(records('sets.jsonl'))
    dual={r[0]:r for r in records('dual.jsonl')}
    bad={}
    L=Counter()
    for n,bank in banks.items():
        print('Maximal graph census',n,audit(bank,n),flush=True)
        classify=prepare(n)
        for c in bank:
            if c in primal:
                p=primal.pop(c)
                if not certify(c,p,dual.pop(c,None)):
                    bad[canon(c.split(),n)]=len(p)
                L[n,len(p)]+=1
            else:
                assert classify(c.split()) in ('fixed','dynamic','adaptive')
                L[n,2**(n+1)]+=1
    assert not dual and not primal
    assert L[4,24]==1 and min(v for n,v in L if n==4)==24
    assert bad[canon("C010101 C232323 C0213".split(),4)]==24
    assert [L[n,2**(n+1)] for n in range(1,5)]==[1,2,181,46731]
    print('Maximal values',sorted(L.items()),flush=True)
    assert all(r[1]==1 for r in records("dual.jsonl"))
    exceptional=set()
    roots=set(bad)
    tested=set()
    for (c,p),d in records('front.jsonl'):
        assert c not in tested and c==canon(c.split(),size(c))
        tested.add(c)
        if not certify(c,p,d):
            bad[c]=len(p)
            if d[1]>1:exceptional.add(c)
    assert exceptional=={"C010102 P121303232 P3","C010102 P2323031213"}
    minimal=[]
    reachable=set()
    # Children must themselves come from actual edge deletions. This also
    # excludes irrelevant extra witnesses from the deficient-type counts.
    todo=list(roots)
    while todo:
        c=todo.pop()
        lower=children(c)
        assert lower<=tested, (c,lower-tested)
        todo.extend((lower-reachable).intersection(bad))
        reachable.update(lower)
        if not lower.intersection(bad):minimal.append(c)
    assert reachable==tested and not roots.intersection(tested)
    assert len(bad)==5266 and len(tested)==25756
    assert Counter(map(size,bad))=={2:2,3:48,4:5216}
    assert Counter(size(c) for c in minimal if not any(c.split().count("P"+str(i))==4 for i in range(size(c))))=={2:1,3:4,4:87}
    assert Counter(size(c) for c in minimal)=={2:1,3:5,4:92}
    print('Nonmaximal checks',len(tested),flush=True)
    print('Deficient types',sorted(Counter((size(c),v) for c,v in bad.items()).items()))
    print('Minimal obstructions',sorted(Counter(size(c) for c in minimal).items()))
    print('Minimal without unused rows',sorted(Counter(size(c) for c in minimal if not any(c.split().count('P'+str(i))==4 for i in range(size(c)))).items()))
    for c in sorted(minimal):
        print('MIN',bad[c],c)
if __name__=='__main__':main()
