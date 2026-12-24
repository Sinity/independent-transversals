#!/usr/bin/env python3
"""Checks for "One label in every row": identity (9.4), Lemma 9.3, the link inequality (9.5), Theorem 9.2 and Proposition 9.4.
Exact fractions (only the comparison with 2^chi uses floats). Standard library, about 40 seconds. Random systems: evidence, not a proof."""
import itertools as it, random, time
from fractions import Fraction as F
rng=random.Random(5); t0=time.time()
def gen(n,d,sizes,ringy):
    lab=[(i,a) for i in range(n) for a in range(sizes[i])]; adj={x:set() for x in lab}
    pr=[(x,y) for x in lab for y in lab if x[0]<y[0]]; rng.shuffle(pr)
    if rng.random()<.3: pr=pr[:rng.randint(0,len(pr))]
    rp=[]
    if ringy:
        for i in range(n):
            j=(i+1)%n
            rp+=[((i,a),(j,b)) for a in range(min(d,sizes[i])) for b in range(d,sizes[j]) if rng.random()<ringy]
    for x,y in rp+pr:
        if y not in adj[x] and len(adj[x])<d and len(adj[y])<d: adj[x].add(y); adj[y].add(x)
    return adj
def count(adj,rows,dead=frozenset()):
    def go(k,bl):
        if k==len(rows): return 1
        return sum(go(k+1,bl|adj[x]) for x in adj if x[0]==rows[k] and x not in bl)
    return go(0,frozenset(dead))
c=0; L1=[None,None]; I3=True; L2=None; ed=None; edc=0
while time.time()-t0<14:
    d=rng.choice([1,2,3,4,5]); al=[rng.randint(0,min(d,2)) for _ in range(3)] if rng.random()<.6 else [rng.randint(0,2*d) for _ in range(3)]
    if sum(al)>2*d: continue
    adj=gen(3,d,[2*d-a for a in al],rng.choice([0,.8,.95])); E=sum(map(len,adj.values()))//2; A=F(sum(al),d); e=F(E,d*d); chi=3-A-e
    Z=F(count(adj,[0,1,2]),d**3); a=[F(x,d) for x in al]
    ci=[F(sum(d-len(adj[x]) for x in adj if x[0]==i),d*d) for i in range(3)]
    W=F(sum(1 for x in adj for y,z in it.combinations(adj[x],2) if y[0]!=z[0]),d**3)
    D=F(sum(1 for x in adj for y,z in it.combinations(adj[x],2) if y[0]!=z[0] and z in adj[y]),3*d**3)
    I3&= Z==(2-A)*(1+chi)+sum(p*q for p,q in zip(a,ci))-a[0]*a[1]*a[2]+W-D and W>=3*D
    if A<=1 or chi>=0:
        s=Z-(2-A)*(1+chi); k=int(chi<0); L1[k]=s if L1[k] is None else min(L1[k],s)
    if A<=1:
        v=float(Z)-2**float(chi); ed=v if ed is None else min(ed,v)
        if float((2-A)*(1+chi))<2**float(chi)-1e-12: edc+=1
    dg=lambda x,j:sum(y[0]==j for y in adj[x])
    e12=sum(dg(x,1) for x in adj if x[0]==0); q=d*(sum(dg(x,1)**2 for x in adj if x[0]==0)+sum(dg(x,0)**2 for x in adj if x[0]==1))
    s=d*d*e12+e12**2-q; L2=s if L2 is None else min(L2,s); c+=1
assert I3 and min(x for x in L1 if x is not None)>=0 and L2>=0
print(c,'three-row systems: (9.4) and V>=3Delta hold; least slack of Lemma 9.3 for chi>=0, chi<0:',*L1,'; of (9.5):',L2)
print('least Z-2^chi for A<=1:',ed,'; systems in which the bound of Lemma 9.3 is below 2^chi:',edc)
# S for n=3,4 (and 5,6)
t1=time.time(); ms={}; eqbad=0; c=0
while time.time()-t1<22:
    n=rng.choice([3,4,4,5]); d=rng.choice([1,2,3]) if n<5 else rng.choice([1,2]); adj=gen(n,d,[2*d]*n,rng.choice([0,.8,.95,1]))
    E=sum(map(len,adj.values()))//2; C=2*(n-F(E,d*d)); tot=0
    for i in range(n): tot+=min(count(adj,[r for r in range(n) if r!=i],adj[x]) for x in adj if x[0]==i)
    s=F(tot,d**(n-1))-n-F(n-2,2)*C; ms[n]=min(ms.get(n,99),s); c+=1
    if n==4 and C==0 and s==0 and count(adj,list(range(4)))!=2*d**4: eqbad+=1
assert min(ms.values())>=0 and eqbad==0
print(c,'graphs, poorest label in every row: least slack of (9.2) by n (n=5 is only a test)',{k:str(v) for k,v in ms.items()},'; n=4: equality with e=n only for N=2d^4')
# unions: abstract extreme values
ok=True; low=None
def val(n,C): # guaranteed (S,Z) lower bounds
    if n==1: return (F(1),F(2)) if C==2 else None
    if n==2: return F(2),2+C/2
    return n+F(n-2,2)*C, 2+F(n-2,n)*C
for a in range(1,25):
    for b in range(a,25):
        for i in range(0,9):
            for j in range(0,9):
                Ca,Cb=F(2*a*i,8),F(2*b*j,8); u,v=val(a,Ca),val(b,Cb)
                if u and v:
                    s=u[0]*v[1]+v[0]*u[1]-(a+b)-F(a+b-2,2)*(Ca+Cb); low=s if low is None else min(low,s)
assert low>0
print('Proposition 9.4: least slack of the bounds, parts up to 24 rows:',low)
