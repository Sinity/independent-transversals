# 8.1, exact: d-regular 3+3, d=2 and 2+2, d=3; envelope from I only; random switches
import random
random.seed(9)
def Z(k,q,adj):
    t=0;M=[((1<<q)-1)<<(q*j) for j in range(k)]
    def rec(i,f):
        nonlocal t
        if i==k:
            p=1
            for m in M:p*=q-bin(f&m).count('1')
            t+=p;return
        for a in range(q):rec(i+1,f|adj[i*q+a])
    rec(0,0);return t
def env(k,q,adj):
    D=[[max(bin(adj[i*q+a]&(((1<<q)-1)<<(q*j))).count('1') for a in range(q)) for j in range(k)] for i in range(k)]
    return max(max(map(sum,D)),max(map(sum,zip(*D))))
for k,d,st in((2,2,3000),(2,3,2500),(3,2,5000)):
    q=2*d;adj=[0]*(k*q)
    for i in range(k):
        for a in range(q):
            j=(i+(a>=d))%k;h=d*(a>=d)
            for b in range(d):adj[i*q+a]|=1<<(j*q+h+b)
    assert Z(k,q,adj)==2*d**(2*k);n=0;b=9
    for s in range(st):
        u,v=random.sample(range(k*q),2);x=adj[u]&~adj[v];y=adj[v]&~adj[u]
        if not x:continue
        a=random.choice([c for c in range(k*q) if x>>c&1]);e=random.choice([c for c in range(k*q) if y>>c&1]);w=(1<<a)|(1<<e)
        adj[u]^=w;adj[v]^=w
        if env(k,q,adj)>2*d and random.random()<.9:adj[u]^=w;adj[v]^=w;continue
        if env(k,q,adj)<=2*d:
            r=Z(k,q,adj)/(2*d**(2*k));assert r>=1;n+=1;b=min(b,r if r>1 else 9)
    print(k,d,'in class',n,'least ratio above 1',b)
