"""Tests for Theorem 2.2 (floating point) and Theorem 3.6 (exact fractions). Standard library only."""
# part 1: q_k against (1-(k-1)/n) q_(k-1), k = 2,3,4, and formula (3.7), random weighted systems
import random,itertools as I
from fractions import Fraction as Q
random.seed(5)
def system(n,l):
    D=random.choice([l,l+1,2*l,3*l])
    w=[]
    for r in range(n):
        c=[1]*l
        for _ in range(D-l): c[random.randrange(l)]+=1
        w.append([Q(a,D) for a in c])
    L=[(r,a) for r in range(n) for a in range(l)]; W={x:w[x[0]][x[1]] for x in L}
    nb={x:set() for x in L}
    pairs=[(x,y) for x in L for y in L if x<y and x[0]!=y[0]]; random.shuffle(pairs)
    if random.random()<.5: pairs.sort(key=lambda p:p[0][1]!=p[1][1])
    if random.random()<.3: pairs=pairs[:len(pairs)*2//3]
    m=lambda S:sum(W[z] for z in S)
    for x,y in pairs:
        nb[x].add(y);nb[y].add(x)
        if any(m(nb[a]|nb[b])>1 for a in (x,y) for b in nb[a]) or any(m(nb[a]|nb[b])>1 for c in(x,y) for a in nb[c] for b in nb[a]):
            nb[x].discard(y);nb[y].discard(x)
    return L,W,nb
def qk(n,l,L,W,nb,k):
    tot=Q(0)
    for R in I.combinations(range(n),k):
        def rec(i,forb):
            if i==k: return Q(1)
            return sum(W[(R[i],a)]*rec(i+1,forb|nb[(R[i],a)]) for a in range(l) if (R[i],a) not in forb)
        tot+=rec(0,frozenset())
    return tot
from math import comb
for n,l,T in((3,3,400),(4,3,400),(4,4,150),(5,3,150),(5,5,8),(6,2,100),(6,3,40),(6,6,2),(7,2,30)):
    best={2:9,3:9,4:9}
    for _ in range(T):
        L,W,nb=system(n,l); q={k:qk(n,l,L,W,nb,k)/comb(n,k) for k in range(1,min(n,4)+1)}
        for k in range(2,min(n,4)+1):
            r=q[k]/((1-Q(k-1,n))*q[k-1]) if q[k-1] else 9
            best[k]=min(best[k],r)
        d={x:sum(W[y] for y in nb[x]) for x in L}; t=sum(W[x]*d[x] for x in L);I2=sum(W[x]*d[x]**2 for x in L)
        U=sum(W[x]*W[y]*(1-sum(W[z] for z in nb[x]|nb[y])) for x in L for y in nb[x])
        H=sum(W[x]*W[y]*sum(W[z] for z in nb[y] if z[0]!=x[0] and z not in nb[x]) for x in L for y in nb[x])
        assert q[3]*n*(n-1)*(n-2)==n*(n-1)*(n-2)-(3*n-4)*t+4*I2+2*U+3*H
    print(n,l,{k:round(float(v),4) for k,v in best.items()},flush=True)
# part 2: the induction for Theorem 2.2
from math import log
w=9;b1=9
for a in range(1,30):
  for i in range(1,50):
    g=i/50; Phi=0; L=0
    for K in range(a+1,a+60):
      L+=-log(1-g/K); y=a+g*(K-a); P=(K+1-g)*L-y*log(y/a)
      W=lambda z:-(z-g)*log(1-g/z)
      br=L-g*log(y/a); inc=br+W(K)-W(y)
      assert abs((P-Phi)-inc)<1e-9; b1=min(b1,br); assert W(K)-W(y)>-1e-12
      Phi=P; w=min(w,P)
print(w,b1)
