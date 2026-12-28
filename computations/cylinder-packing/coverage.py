"""Exhaustiveness via two independent integer counts. Uses only Python's standard library."""
from math import comb, factorial, prod
from functools import lru_cache
from itertools import permutations
from collections import Counter

@lru_cache(None)
def count(state):
    """Count simple labelled multipartite graphs for a prescribed degree on each vertex.
    A pair in state gives the numbers of degree-one and degree-two vertices in one part.
    Pick a particular live vertex. All its neighbours are in other parts.
    """
    if not any(a or b for a,b in state): return 1
    v=next(i for i,(a,b) in enumerate(state) if a or b)
    a,b=state[v]
    k=1 if a else 2
    new=list(state)
    new[v]=(a-1,b) if a else (a,b-1)
    groups=[(i,j,m) for i,t in enumerate(state) if i!=v for j,m in enumerate(t) if m]
    def choose(pos,left,factor):
        if not left: return factor*count(tuple(sorted(new)))
        ans=0
        for g in range(pos,len(groups)):
            i,j,m=groups[g]
            # Use original multiplicities so no selected neighbour is used twice.
            x,y=new[i]
            for u in range(1,min(left,m)+1):
                new[i]=(x-u,y) if j==0 else (x+u,y-u)
                ans+=choose(g+1,left-u,factor*comb(m,u))
            new[i]=(x,y)
        return ans
    return choose(0,k,1)

def labelled(n):
    """Unsaturated vertices in different parts must already be adjacent.
    Thus all unsaturated vertices lie in one part, or they form one isolated edge.
    """
    ans=count(((0,4),)*n)
    for z in range(5):
        for o in range(5-z):
            if z+o==0:continue
            state=((o,4-z-o),)+((0,4),)*(n-1)
            ans+=n*comb(4,z)*comb(4-z,o)*count(tuple(sorted(state)))
    if n>=2:
        ans+=comb(n,2)*16*count(((0,3),)*2+((0,4),)*(n-2))
    return ans

@lru_cache(None)
def relabel(s,n):
    """Canonical code of one connected coloured component for every row permutation.
    Its first letter is P for path or C for cycle. Digits are row colours.
    """
    word=s[1:]; kind=s[0]
    assert kind in ('C','P') and word and all(0<=int(x)<n for x in word)
    assert all(x!=y for x,y in zip(word,word[1:]))
    if kind=='C': assert len(word)>=3 and word[0]!=word[-1]
    def options(w):
        if kind=='P':
            return [w] if len(w)==1 else [w,w[::-1]]
        return [v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w))]
    # For paths with one vertex there is only one automorphism.
    auto=options(word).count(word)
    orbit=tuple(kind+min(options(word.translate(str.maketrans('0123'[:n],''.join(p))))) for p in permutations('0123'[:n]))
    return auto,orbit

def to_graph(code,n):
    used=[0]*n
    edges=[]
    for s in code:
        u=[]
        for v in map(int,s[1:]):
            u.append(4*v+used[v]);used[v]+=1
        edges.extend([a,b] for a,b in zip(u,u[1:]))
        if s[0]=='C':edges.append([u[-1],u[0]])
    assert used==[4]*n
    return dict(rows=[[1]*4 for _ in range(n)],d=2,edges=edges)

def audit(lines,n):
    union=0;seen=set()
    for line in lines:
        code=line.split()
        autot,orb=zip(*(relabel(s,n) for s in code))
        different={tuple(sorted(v)) for v in zip(*orb)}
        rep=min(different)
        assert rep not in seen
        seen.add(rep)
        c=to_graph(code,n)
        deg=Counter(v for edge in c['edges'] for v in edge)
        adj={tuple(sorted(e)) for e in c['edges']}
        free=[v for v in range(4*n) if deg[v]<2]
        assert all(i//4==j//4 or (i,j) in adj for i in free for j in free if i<j)
        assert max(deg.values(),default=0)<=2
        # The number of ways to name labels of a fixed colouring, divided by the colour-preserving automorphisms.
        autos=prod(autot)*prod(factorial(k) for k in Counter(rep).values())
        many,extra=divmod(factorial(4)**n,autos)
        assert not extra
        union+=len(different)*many
        if relabel.cache_info().currsize>25000: relabel.cache_clear()
    target=labelled(n)
    assert union==target,(union,target,n)
    return len(seen),union
