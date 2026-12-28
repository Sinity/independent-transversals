"""Refute an integer cover of the fractional optimum via tightness."""
from certify import *
def checkgap(code,packing,d):
    assert not certify(code,packing,d)
    n=size(code)
    cost,hits,extends,edge=tables(n)
    legal=(1<<(4**n))-1
    for a,b in to_graph(code.split(),n)['edges']:legal &= ~edge[a,b]
    used=sum(1<<p for p in packing)
    tight=[x&legal for c,x in zip(cost,extends) if (x&used).bit_count()==c]
    # Every selected cylinder has to be tight and its restriction to
    # the packing must be disjoint from all other selected cylinders.
    calls=Counter()
    def exact(uncovered,candidates,dep):
        calls[dep]+=1
        if not uncovered:return ()
        s=uncovered
        best=None
        while s:
            i=s&-s
            s-=i
            choices=[z for z in candidates if z&i]
            if not choices:return None
            if best is None or len(choices)<len(best):best=choices
        for z in best:
            w=exact(uncovered&~z,[r for r in candidates if not (z&r&used)],dep+1)
            if w is not None:return (z,)+w
        return None
    cover=exact(legal,tight,0)
    return cover is None, (len(tight),legal.bit_count(),sum(calls.values()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    needed={'C010102 P121303232 P3','C010102 P2323031213'}
    for (code,p),d in records('front.jsonl'):
        if code in needed:
            assert len(p)==31 and d[1:3]==[2,62]
            ok,stats=checkgap(code,p,d)
            assert ok
            print(code,'packing and fractional cover 31, integer cover 32', stats)
            needed.remove(code)
    assert not needed
