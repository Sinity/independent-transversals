"""Own exact test of the new steps of Theorem 13.2 at z_i >= 1.65: overlap claim, lower bound for sum m g, I_jk, (13.15), (13.9), the theorem. Fractions; labels with unequal masses."""
import random,time,sys
from fractions import Fraction as F
from math import isqrt,comb
R=random.Random(int(sys.argv[1])); T=float(sys.argv[2]); z0=F(33,20); u=2+z0; r=1/u
def low(q): N=10**15; return F(isqrt(q.numerator*N*N//q.denominator),N)
ze=(u-low(u*u-8))/4; xi=(u-low(u*u-4))/2; ka=(ze/r)*(xi/r)**2/(1-2*ze*xi)
assert 2*ze<=1 and ze<=z0/u and ka<F(18175,10000) and 2*r*ka<F(9959,10000); print('constants: zeta',float(ze),'xi',float(xi),'kappa',float(ka),'2 r kappa',float(2*r*ka))
def Rn(n,z): return sum(F(2*n,2*n-k)*comb(2*n-k,k)*z**(n-k) for k in range(n+1))
least={}
def rec(k,v):
    assert v>=0,(k,v); least[k]=min(least.get(k,v),v)
t0=time.time(); c=0
while time.time()-t0<T:
    n=R.choice([3,3,4,5]); D=R.choice([1,2,3,4]); lab=[];row=[];half=[]
    for i in range(n):
        for h in 0,1:
            q=D
            while q: a=R.randint(1,q); lab.append(a);row.append(i);half.append(h);q-=a
    L=len(lab)
    if L>17: continue
    adj=[0]*L; ld=[0]*L
    def add(x,y):
        if not adj[x]>>y&1 and ld[x]+lab[y]<=D and ld[y]+lab[x]<=D: adj[x]|=1<<y;adj[y]|=1<<x;ld[x]+=lab[y];ld[y]+=lab[x]
    k=R.choice([0,.8,1])
    P=[(x,y) for x in range(L) for y in range(L) if row[x]<row[y]]; R.shuffle(P)
    for x,y in [(x,y) for x in range(L) for y in range(L) if row[y]==(row[x]+1)%n and half[x] and not half[y]]:
        if R.random()<k: add(x,y)
    for x,y in P[:R.randint(0,len(P))]: add(x,y)
    m=[F(a,D) for a in lab]; z=[z0+R.choice([0,0,0,F(1,5),1,6]) for _ in range(n)]; rr=[1/(2+q) for q in z]; rows=[[x for x in range(L) if row[x]==i] for i in range(n)]
    memo={}
    def Z(A,w=None):   # total weight; with w: weight times (N_w-1)^+
        key=(A,w)
        if key in memo: return memo[key]
        def go(t,b,N):
            if t==len(A): return F(1) if w is None else F(max(0,N-1))
            i=A[t]; return z[i]*go(t+1,b,N)+sum(m[x]*go(t+1,b|adj[x],N+(w is not None and adj[w]>>x&1)) for x in rows[i] if not b>>x&1)
        memo[key]=go(0,0,0); return memo[key]
    al=tuple(range(n)); om=lambda *q: tuple(i for i in al if i not in q)
    l=[[sum((m[y] for y in rows[j] if adj[x]>>y&1),F(0)) for j in al] for x in range(L)]
    y={(j,i):Z(om(i,j))/Z(om(i)) for i in al for j in al if i!=j}
    M=[[sum(m[x]*l[x][j] for x in rows[i]) for j in al] for i in al]
    left=sum(M[i][j]*y[j,i] for i,j in y.__iter__() if False) if False else sum(M[i][j]*y[j,i] for i in al for j in al if i!=j)
    b=sum(2+z[i]-Z(al)/Z(om(i)) for i in al)
    for w in range(L):
        j=row[w]; rec('overlap used once',Z(om(j),w)/Z(om(j))-sum(l[w][i]*y[j,i]*Z(om(i,j),w)/Z(om(i,j)) for i in al if i!=j))
    dum=sum(m[x]*rr[row[x]]*(1-sum(l[x])) for x in range(L)); sI=lt=F(0)
    for j in al:
        for k2 in range(j):
            I=I2=F(0)
            for w in rows[j]:
                for v in rows[k2]:
                    if adj[w]>>v&1: s,t=l[w][k2],l[v][j]; I+=m[w]*m[v]*((1-s)+(1-t)-2*ze*(1-s)*(1-t)); I2+=m[w]*m[v]*(1-s*t)
            q=M[j][k2]; rec('I_jk',min(I-I2,I2-q*(1-q),I)); sI+=rr[j]*rr[k2]*I
            if q<=1: lt+=rr[j]*rr[k2]*q*(1-q)
    X=F(0)
    for q in z:
        x=F(0)
        for _ in range(n-1): x=1/(2+q-x)
        X+=2*x
    rec('saving: left - sum b - sum r r I + r*dummies',left-b-sI+r*dum); rec('(13.15)',X-dum+2*r*ka*lt-left); rec('(13.9)',X-b)
    p=F(1)
    for q in z: p*=Rn(n,q)
    rec('theorem, n-th powers',Z(al)**n-p); c+=1
print(c,'systems; least slack:',{k:float(v) for k,v in least.items()})
