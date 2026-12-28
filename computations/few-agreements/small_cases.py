"""Small cases for "Independent transversals with few agreements" (standard library only).
(1) Proof: the two identities at the end of Case C of Lemma 11, by exact evaluation at 15 values per variable.
(2) Test: the rule (5), ((k+2)r-n) d N_I <= c_k sum_i N_{I-i} for all sets I of rows, on random graphs.
(3) Test: Lemma 11 on random systems of three sets."""
from fractions import Fraction as F
def FF(a,b,g,s,t): return b*g*(3*a+b)-s*(F(1,2)+t/2+g+b*g-s/2)
pts=[F(k,7) for k in range(1,16)]; n=0
for g in pts:
    for s in pts:
        N=1+s-g
        if N==0: continue
        d=2*g*g/(1+g)-s; Q=1-2*g-g*g
        h=N/2; t=(h-s)/h
        assert FF(h,h,g,s,t)*2*N*(1+g)==(g-s)*(2-2*g+s)*(Q+(1+g)*d)*(1+g); n+=1
        a=N-g; t=(g-s)/g
        assert FF(a,g,g,s,t)==g*g*Q/(1+g)+(1+g)*(1-2*g)*d+(1+g)/(2*g)*d*d,(g,s)
print('identities exact at',n,'grid points, 15 values per variable')
import itertools, random
from fractions import Fraction as F
random.seed(1)
C={2:F(1),3:F(3),4:F(6),5:F(37,3)}
def graph(n,d,p):
    V=[(r,i) for r in range(n) for i in range(2*d)]; deg=dict.fromkeys(V,0); adj={v:set() for v in V}
    P=[(u,v) for u,v in itertools.combinations(V,2) if u[0]!=v[0]]; random.shuffle(P)
    for u,v in P:
        if deg[u]<d and deg[v]<d and random.random()<p:
            adj[u].add(v); adj[v].add(u); deg[u]+=1; deg[v]+=1
    return V,adj
def trans(n,d,adj):
    out=[]
    def go(r,ch):
        if r==n: out.append(tuple(c[1] for c in ch)); return
        for i in range(2*d):
            if not any((r,i) in adj[c] for c in ch): go(r+1,ch+[(r,i)])
    go(0,[]); return out
worst={a:F(0) for a in C}; tested=0
for n,d,reps in ((2,1,20),(3,1,60),(4,1,80),(5,1,60),(6,1,30),(3,2,60),(4,2,50),(5,2,12),(3,3,25),(4,3,6)):
    for _ in range(reps):
        V,adj=graph(n,d,random.choice([.6,.9,1])); T=trans(n,d,adj)
        for X in random.sample(T,min(len(T),12)):
            cnt={}
            for Y in T:
                m=sum(1<<i for i in range(n) if X[i]==Y[i]); cnt[m]=cnt.get(m,0)+1
            N=[sum(c for m,c in cnt.items() if m&D==D) for D in range(1<<n)]
            for D in range(1,1<<n):
                r=bin(D).count('1'); s=sum(N[D&~(1<<i)] for i in range(n) if D>>i&1)
                for a,c in C.items():
                    if a*r>n:
                        q=F((a*r-n)*d*N[D],s)/c; tested+=1
                        if q>worst[a]: worst[a]=q
                        assert q<=1,(n,d,X,D,a,q)
print('agreement tests',tested,{a:round(float(x),4) for a,x in worst.items()})
wr=F(10)
for _ in range(60000):
    k=random.choice([2,3,4,6]); unit=F(1,k)
    sz=[random.randrange(k,2*k+1) for _ in range(3)]
    if sum(sz)<=4*k: continue
    V=[(r,i) for r in range(3) for i in range(sz[r])]; deg=dict.fromkeys(V,0); adj=set()
    P=[(u,v) for u,v in itertools.combinations(V,2) if u[0]!=v[0]]; random.shuffle(P)
    if random.random()<.5: P.sort(key=lambda e:random.random()+(e[0][0]+e[1][0]==random.choice([1,2,3])))
    for u,v in P:
        if deg[u]<k and deg[v]<k: adj.add((u,v)); deg[u]+=1; deg[v]+=1
    M=sum(1 for x in range(sz[0]) for y in range(sz[1]) if ((0,x),(1,y)) not in adj for z in range(sz[2]) if ((0,x),(2,z)) not in adj and ((1,y),(2,z)) not in adj)
    q=F(M,k**3)/(F(sum(sz),k)-4); wr=min(wr,q); assert q>=F(1,2)
print('triple min ratio',float(wr))
