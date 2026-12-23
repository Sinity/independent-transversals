# item 5: conversion of rows to two unit choices: Z not increased, degrees<=1, then elimination
import random
from fractions import Fraction as F
random.seed(7)
def Z(mass,t,rows):
    def rec(i,ch,w):
        if i==len(rows):return w
        s=F(0)
        for v in range(len(mass[rows[i]])):
            f=w*mass[rows[i]][v]
            for (j,u) in ch: f*=1-t.get(((rows[i],v),(j,u)),0)
            if f: s+=rec(i+1,ch+[(rows[i],v)],f)
        return s
    return rec(0,[],F(1))
def two(mass,t,i,ab): # replace row i by halves with conflict ab[x]=(a,b)
    m=dict(mass);m[i]=[F(1),F(1)];T={k:v for k,v in t.items() if k[0][0]!=i and k[1][0]!=i}
    for x,(a,b) in ab.items():
        for h,c in enumerate((a,b)):
            if c:T[((i,h),x)]=c;T[(x,(i,h))]=c
    return m,T
def degs(mass,t):
    D={}
    for (u,v),c in t.items():D[u]=D.get(u,0)+mass[v[0]][v[1]]*c
    return max(D.values(),default=0)
cnt=0;over=0;fails=0
for trial in range(6000):
    n=random.randint(3,4);d=random.choice((1,2,2,3)) if n==3 else random.choice((1,2)); q=2*d
    mass={i:[F(1,d)]*q for i in range(n)};t={};deg={}
    links=[(i,j) for i in range(n) for j in range(i) if random.random()<.75 or n==3]
    E=[((i,a),(j,b)) for i,j in links for a in range(q) for b in range(q)];random.shuffle(E)
    if random.random()<.5:E.sort(key=lambda e:(e[0][1]//d+e[1][1]//d+random.random()))
    for u,v in E:
        if deg.get(u,0)<d and deg.get(v,0)<d:
            deg[u]=deg.get(u,0)+1;deg[v]=deg.get(v,0)+1;t[u,v]=t[v,u]=F(1)
    z=Z(mass,t,list(range(n)));assert z>=2
    order=list(range(n));random.shuffle(order)
    for i in order:
        r={}
        for (u,v),c in t.items():
            if u[0]==i:r[v]=r.get(v,0)+c*mass[i][u[1]]
        P=sorted({v[0] for v in r});mm={j:sum(mass[v[0]][v[1]]*c for v,c in r.items() if v[0]==j) for j in P}
        if len(P)==1: ab={v:(c/2,c/2) for v,c in r.items()}
        elif len(P)==2 and max(mm.values())<=1: ab={v:((c,0) if v[0]==P[0] else (0,c)) for v,c in r.items()}
        else: continue
        mass,t=two(mass,t,i,ab);z2=Z(mass,t,list(range(n)))
        assert z2<=z and degs(mass,t)<=1;z=z2;cnt+=1
        # eliminate i
        rows=[x for x in mass if x!=i]
        T={}
        for x in [(j,a) for j in rows for a in range(len(mass[j]))]:
            for y in [(j,a) for j in rows for a in range(len(mass[j]))]:
                if x[0]!=y[0]:
                    a,b=ab.get(x,(0,0));e,f=ab.get(y,(0,0));c=1-(1-t.get((x,y),0))*(1-a*f-b*e);assert 0<=c<=1
                    if c:T[x,y]=c
        M={j:mass[j] for j in rows};assert degs(M,T)<=1;z3=Z(M,T,rows);assert 2<=z3<=z
print('conversions+eliminations ok',cnt)
