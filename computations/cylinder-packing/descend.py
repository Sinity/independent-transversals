"""Exact relabelling and edge deletion for paths and cycles of maximum degree two."""
from itertools import permutations
from functools import lru_cache

@lru_cache(maxsize=90000)
def names(c,n):
    t,w=c[0],c[1:]
    def reduced(s):
        if t=='P':return 'P'+min(s,s[::-1])
        return 'C'+min(z[i:]+z[:i] for z in (s,s[::-1]) for i in range(len(s)))
    alphabet='0123'[:n]
    return tuple(reduced(w.translate(str.maketrans(alphabet,''.join(p)))) for p in permutations(alphabet))

def canon(words,n):
    return ' '.join(min(sorted(v) for v in zip(*(names(c,n) for c in words))))

def size(code):
    return sum(len(c)-1 for c in code.split())//4

def children(code):
    n=size(code)
    a=code.split()
    out=set()
    for i,c in enumerate(a):
        s=c[1:]
        other=a[:i]+a[i+1:]
        if c[0]=='C':
            for j in range(len(s)):
                out.add(canon(other+['P'+s[j:]+s[:j]],n))
        else:
            for j in range(1,len(s)):
                out.add(canon(other+['P'+s[:j],'P'+s[j:]],n))
    return out
