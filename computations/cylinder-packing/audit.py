"""Independent bit-parallel classification and an orbit census. Python 3.10+."""
from itertools import product, permutations
from collections import Counter, defaultdict
from pathlib import Path
from coverage import audit as census, to_graph
import sys
def prepare(n):
    # A bit for each box. The six pairs are ordered so that a shift by
    # 3*6**j exchanges the two halves of one partition in coordinate j.
    N=6**n
    allbits=(1<<N)-1
    zero=[sum(1<<x for x in range(N) if (x//(6**i))%6==0) for i in range(n)]
    pairs=[(0,1),(0,2),(0,3),(2,3),(1,3),(1,2)]
    tags=[(sum(zero[i]<<(k*6**i) for k,(a,b) in enumerate(pairs) if x==a),
           sum(zero[i]<<(k*6**i) for k,(a,b) in enumerate(pairs) if x==b))
           for i in range(n) for x in range(4)]
    planes=1<<(n-1)
    # Each plane chooses one orientation of the n pairs up to a global flip.
    bad={}
    for x,(a,b) in enumerate(tags):
        for y,(c,d) in enumerate(tags):
            if x//4==y//4:continue
            bad[x,y]=sum((((a&c)|(b&d)) if (((s>>(x//4))^(s>>(y//4)))&1)==0
                             else ((a&d)|(b&c)))<<(N*s) for s in range(planes))
    family=(1<<(planes*N))-1
    def collapse(bits,i):
        stride=6**i
        both=bits&(bits>>(3*stride))
        return zero[i]&(both|(both>>stride)|(both>>(2*stride)))
    def orders(bits,rest):
        if not bits:return False
        return not rest or any(orders(collapse(bits,i),rest-{i}) for i in rest)
    def classify(code):
        bits=family
        for e in to_graph(code,n)['edges']:
            bits &= ~bad[tuple(e)]
        span=planes
        while span>1:
            span//=2
            bits |= bits>>(span*N)
        bits &= allbits
        # For a fixed pairing every one of its coin strings must work.
        static=bits
        for i in range(n):
            base=6**i
            static &= (static>>(3*base)) & (zero[i]|(zero[i]<<base)|(zero[i]<<(2*base)))
        if static:return 'fixed'
        # Recursive collapse and the following dynamic program implement the same existential order choice at a fixed level or per branch.
        if orders(bits,set(range(n))):return 'dynamic'
        dp={0:bits}
        for mask in range(1,1<<n):
            q=0
            for i in range(n):
                if mask>>i&1:q |= collapse(dp[mask^(1<<i)],i)
            dp[mask]=q
        if dp[(1<<n)-1]:return 'adaptive'
        # In a degree-two graph on up to four rows a rainbow odd cycle
        # necessarily has length three.
        if any(s[0]=='C' and len(s)==4 for s in code):return 'odd'
        return 'open'
    return classify
