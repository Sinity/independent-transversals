"""Tests for paper/partial-transversals.pdf (standard library only).
Theorems 1 and 2 on random systems, by complete enumeration with exact fractions, and
floating-point values of the curves in Figure 1. Evidence only; not part of the proofs."""
import itertools, random, math
from fractions import Fraction as F
random.seed(7)
def coeffs(n,k,adj):
    """T_j times k^j: number of compatible selections of j labels, rows of 2k labels"""
    c=[0]*(n+1)
    def go(r,ch):
        if r==n: c[len(ch)]+=1; return
        go(r+1,ch)
        for i in range(2*k):
            if not any((r,i) in adj[v] for v in ch): go(r+1,ch+[(r,i)])
    go(0,[]); return c
def make(n,k,p,ring):
    V=[(r,i) for r in range(n) for i in range(2*k)]; adj={v:set() for v in V}
    if ring:
        for r in range(n):
            for i in range(k):
                for j in range(k,2*k):
                    if random.random()<p: a,b=(r,j),((r+1)%n,i); adj[a].add(b); adj[b].add(a)
    P=[(u,v) for u,v in itertools.combinations(V,2) if u[0]!=v[0]]; random.shuffle(P)
    for u,v in P:
        if v not in adj[u] and len(adj[u])<k and len(adj[v])<k and random.random()<p: adj[u].add(v); adj[v].add(u)
    return V,adj
low=9; cnt=0
for n,k,reps in ((3,1,40),(4,1,60),(5,1,60),(6,1,40),(3,2,60),(4,2,40),(5,2,8),(3,3,25)):
    for _ in range(reps):
        V,adj=make(n,k,random.choice([.7,.9,1]),random.random()<.5); c=coeffs(n,k,adj)
        D=sum(F(1,k)*(1-F(len(adj[v]),k)) for v in V)
        S=sum(F(1,k)*sum(1 for x in adj[v] for y in adj[v] if x[0]!=y[0])/k**2 for v in V)
        for r in (F(1,10),F(3,10),F(1,2),F(57,100),F(62,100),F('.628')):
            t=r/(1-r)**2; Q=sum(F(x,k**j)*t**j for j,x in enumerate(c)); q=t**n*(r**-n+r**n)
            assert Q>=q; cnt+=1
            if r>=F(1,2) and D+S>0:
                g=math.log(Q/q)/float(.07*float(D)+.001*float(S)); low=min(low,g); assert g>1
print(cnt,'comparisons; least gain over the stated lower bound',round(low,3))
def b(t):
    z=1/t; x=1.0
    for _ in range(200000):
        y=math.exp(-1/(z+2*x))
        if abs(x-y)<1e-15: break
        x=y
    return x
X=1.48796206; ts=X*X/(X-1); print('t*',ts)
def worst(t):
    r=(math.sqrt(1+4*t)-1)/(math.sqrt(1+4*t)+1); a=1-r; bb=a if t<3.0708694 else b(t); return 2*bb/(1/t+2*bb)
print(' '.join('(%.3f,%.4f)'%(t,worst(t)) for t in (1,1.5,2,2.5,3,3.07,3.4,3.7,4,4.2,4.4,4.5,4.53,4.5372)))
print(' '.join('(%.3f,%.4f)'%(t,worst(t)) for t in (4.538,4.6,4.8,5,5.5,6)))
print(' '.join('(%.3f,%.4f)'%(t,1-1/math.sqrt(1+4*t)) for t in (1,1.5,2,2.5,3,3.5,4,4.5,5,5.5,6)))
print('b(4.54)',b(4.54),worst(4.54),1-1/math.sqrt(1+4*4.54))
