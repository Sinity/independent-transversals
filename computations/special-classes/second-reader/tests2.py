import random
from fractions import Fraction as F
from itertools import product,permutations
from math import log,exp,prod
random.seed(77)
eta=lambda u:u*log(u) if u>0 else 0.
# Lemma 6.4: S by brute force against the bound, random alpha,kappa; and Lemma 6.3
def wv(k,z=.2):
    v=[0 if random.random()<z else random.random()**2 for _ in range(k)];s=sum(v) or 1;c=random.choice((1,random.random()));return [x*c/s for x in v]
bad=0;mn=9;N=0
for _ in range(6000):
    k=random.choice((2,3));m=random.randint(k-1 or 1,5);E=[]
    while len(E)<m:
        i,j=random.sample(range(k),2);E.append((i,j))
    at=[[e for e in range(m) if i in E[e]] for i in range(k)]
    al=[dict(zip(at[i],wv(len(at[i])))) for i in range(k)];ka=[{e:random.uniform(.05,1) for e in at[i]} for i in range(k)];k0=[random.uniform(.05,1) for _ in range(k)]
    A=[al[i][e]+al[j][e] for e,(i,j) in enumerate(E)];S=0
    for sel in product(*[[None]+at[i] for i in range(k)]):
        p=1
        for i,s in enumerate(sel):p*=k0[i]*max(0,1-sum(al[i].values())) if s is None else ka[i][s]*al[i][s]
        for e,(i,j) in enumerate(E):
            q=(sel[i]==e)+(sel[j]==e);p*=(2,1,max(0,A[e]-1)/2)[q]
        S+=p
    r=sum(sum(al[i][e]*log(ka[i][e]) for e in at[i])+max(0,1-sum(al[i].values()))*log(k0[i]) for i in range(k))
    for e,(i,j) in enumerate(E):
        a,b=al[i][e],al[j][e]
        r+= (1-A[e])*log(2)-eta(1-A[e])+eta(1-a)+eta(1-b) if A[e]<=1 else eta(a)+eta(b)-(A[e]-1)*log(2)
    N+=1
    if S<=0: bad+=r>-600;continue
    mn=min(mn,log(S)-r);bad+=log(S)<r-1e-9
print('6.4',N,'bad',bad,'min slack',mn,flush=True)
# 8.4 with random vector laws, adversarial hill climbing on slack; lambda=7/15
lam=7/15
def slack(P,V):
    k=len(V[0]);b=[sum(p*v[j] for p,v in zip(P,V)) for j in range(k)]
    return lam*(1-sum(p*sum(x*x for x in v) for p,v in zip(P,V)))-(-sum((1-x)*log(1-x) if x<1 else 0 for x in b)-log(2))
def okv(V):return sum(max(v[j] for v in V) for j in range(len(V[0])))<=2
best=9;cnt=0
for run in range(400):
    k=random.randint(2,6);s=random.randint(1,4)
    nr=lambda:(lambda v:[x/sum(v) for x in v])([random.random()**random.choice((1,3,9))+1e-12 for _ in range(k)])
    while 1:
        V=[nr() for _ in range(s)]
        if okv(V):break
    P=[1/s]*s;cur=slack(P,V)
    for it in range(400):
        W=[v[:] for v in V];Q=P[:];v=random.choice(W);i,j=random.sample(range(k),2);x=random.random()*v[i];v[i]-=x;v[j]+=x
        if s>1:
            a,b=random.sample(range(s),2);x=random.random()*.3*Q[a];Q[a]-=x;Q[b]+=x
        if okv(W) and slack(Q,W)<cur:V,P,cur=W,Q,slack(Q,W)
        cnt+=1
    best=min(best,cur)
print('8.4 steps',cnt,'min slack',best,flush=True)
# 8.3 k<=4, hill climb on ratio
def per(M):
    n=len(M);return sum(prod(M[i][p[i]] for i in range(n)) for p in permutations(range(n)))
def rat(U):
    k=len(U);s=[sum(r[j] for r in U) for j in range(k)]
    if max(s)>2+1e-12:return 9
    q=per([[x*exp(lam*(1-x)) for x in r] for r in U]);return prod(s)/q if q>1e-9 else 9
best=9
for run in range(300):
    k=random.randint(2,5);U=[(lambda v:[x/sum(v) for x in v])([random.random()**3+1e-9 for _ in range(k)]) for _ in range(k)];c=rat(U)
    for it in range(250):
        W=[r[:] for r in U];r=random.choice(W);i,j=random.sample(range(k),2);x=random.random()*r[i];r[i]-=x;r[j]+=x
        if rat(W)<c:U,c=W,rat(W)
    best=min(best,c)
print('8.3 min quotient',best,flush=True)
# Exact counts: Theorem 6.1 (theta with 3-5 paths, K4 no), d<=2; Theorem 7.1 ; Theorem 8.1
def count(n,d,adj):
    q=2*d;tot=0
    def rec(i,free):
        nonlocal tot
        r=free>>(i*q)&((1<<q)-1)
        if i==n-1: tot+=bin(r).count('1');return
        for a in range(q):
            if r>>a&1: rec(i+1,free&~adj[i*q+a])
    rec(0,(1<<n*q)-1);return tot
def climb(n,d,links,cons,floor,steps,good=lambda A:True):
    q=2*d;P=[(i*q+a,j*q+b) for i,j in links for a in range(q) for b in range(q) if cons(a,b)]
    adj=[0]*(n*q);deg=[0]*(n*q)
    def tog(u,v):
        s=-1 if adj[u]>>v&1 else 1;adj[u]^=1<<v;adj[v]^=1<<u;deg[u]+=s;deg[v]+=s
    cur=count(n,d,adj);mn=cur
    for it in range(steps):
        ch=[];u,v=random.choice(P);tog(u,v);ch.append((u,v))
        for x in(u,v):
            if deg[x]>d:
                ys=[y for y in range(n*q) if adj[x]>>y&1 and y not in(u,v)]
                y=random.choice(ys);tog(x,y);ch.append((x,y))
        ok=max(deg)<=d and good(adj);z=count(n,d,adj) if ok else 0
        if ok: assert z>=floor,(z,floor);mn=min(mn,z)
        if not ok or z>cur*(1+.15*random.random()**4):
            for u,v in reversed(ch):tog(u,v)
        else:cur=z
    return mn
for lens in((2,2,2),(2,2,3),(2,2,2,2),(2,3,3),(2,2,2,2,2)):
  for d in(1,2):
    n=2;L=[]
    for l in lens:
        c=[0]+list(range(n,n+l-1))+[1];n+=l-1;L+=list(zip(c,c[1:]))
    if (2*d)**n>70000:continue
    m=len(lens);fl=max(2,2**(m-2))*d**n
    print('6.1 theta',lens,'d',d,'n',n,'floor',fl,'theirs 2^(t-1)d^n',2**(m-1)*d**n,'min',climb(n,d,L,lambda a,b:1,fl,150 if n>6 else 700),flush=True)
# 7.1 d=2: 2 red 2 blue, cap 1 per row (half of 2)
def cap(n,q):
    ms=[((1<<q//2)-1)<<(i*q+h*q//2) for i in range(n) for h in(0,1)]
    return lambda A:all(bin(a&m).count('1')<=q//4 for a in A for m in ms)
for n in(4,5,6):
    print('7.1 n',n,'2d^n',2**(n+1),'min',climb(n,2,[(i,j) for i in range(n) for j in range(i+1,n)],lambda a,b:(a<2)!=(b<2),2**(n+1),400,cap(n,4)),flush=True)
