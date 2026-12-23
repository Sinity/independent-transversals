# own exact tests of 3.1/3.2, 2.2, 4.2, 5.1 on random systems
import random,sys
from fractions import Fraction as F
from itertools import product,permutations
from math import log,exp,prod
random.seed(20261223)
def Z(m,t):   # m: row->list masses (dict label->mass), t: dict frozenset(pair)->strength
    rows=list(m);tot=F(0)
    def rec(k,w,ch):
        nonlocal tot
        if k==len(rows): tot+=w;return
        for x,mx in m[rows[k]].items():
            u=w*mx
            for y in ch:
                u*=1-t.get(frozenset((x,y)),0)
                if u==0:break
            if u: rec(k+1,u,ch+[x])
    rec(0,F(1),[]);return tot
def load(m,t):
    L={};mass={x:v for r in m.values() for x,v in r.items()}
    for p,c in t.items():
        a,b=tuple(p);L[a]=L.get(a,0)+mass[b]*c;L[b]=L.get(b,0)+mass[a]*c
    return max(L.values(),default=0)
def rnd(n,d,dens=1.0,allowed=None,groups=None):
    V=[(i,a) for i in range(n) for a in range(2*d)];deg=dict.fromkeys(V,0);t={}
    P=[(u,v) for u in V for v in V if u<v and u[0]!=v[0] and (allowed is None or allowed(u,v))];random.shuffle(P)
    wt={(i,j):random.random() for i in range(n) for j in range(n)}
    P.sort(key=lambda p:random.random()*wt[p[0][0],p[1][0]])
    for u,v in P:
        if deg[u]<d and deg[v]<d and random.random()<dens: t[frozenset((u,v))]=F(1);deg[u]+=1;deg[v]+=1
    m={i:{(i,a):F(1,d) for a in range(2*d)} for i in range(n)};return m,t
def nb(t):
    N={}
    for p in t:
        a,b=tuple(p);N.setdefault(a,set()).add(b);N.setdefault(b,set()).add(a)
    return N
def lower(e,f):
    if f<=1:return .5*log(2-e)+.5*log(2-e-f)
    return (2*log(2-e)+2*log(2-e-f)+log(1-e)+log(3-e-f))/6
cnt=bad=non=0;worst=9
for _ in range(2500):
    n=random.choice((3,4,5));d=random.choice((1,2,3)) if n<5 else 2
    m,t=rnd(n,d,random.choice((.3,.6,1)));N=nb(t);R=range(n)
    D={(j,i):max(sum(x[0]==i for x in N.get((j,a),())) for a in range(2*d))/d for i in R for j in R if i!=j}
    c=random.randint(1,n-1);M=random.sample(R,c);O=[i for i in R if i not in M]
    e={i:sum(D[j,i] for j in M) for i in O};f={i:sum(D[j,i] for j in O if j!=i) for i in O}
    if any(e[i]+f[i]>=2-1e-9 for i in O):continue
    z=Z(m,t);zm=Z({i:m[i] for i in M},t);lb=float(zm)*exp(sum(lower(e[i],f[i]) for i in O))
    cnt+=1;bad+=float(z)<lb-1e-9;worst=min(worst,float(z)/lb)
print('3.2 bound with core',cnt,'bad',bad,'least ratio',worst,flush=True)
def average(m,t,i,kind,halves=None):
    r={}
    for p,c in t.items():
        a,b=tuple(p)
        if b[0]==i:a,b=b,a
        if a[0]==i:
            h=0 if halves is None or a in halves[0] else 1
            r.setdefault(b,[F(0),F(0)])[h]+=m[i][a]*c
    A,B=(i,'A'),(i,'B');T={p:c for p,c in t.items() if all(x[0]!=i for x in p)}
    part=sorted({v[0] for v in r})
    for v,(x,y) in r.items():
        if kind=='nested':a,b=x,y
        elif kind=='one':a=b=(x+y)/2
        else:a,b=(x+y,F(0)) if v[0]==part[0] else (F(0),x+y)
        assert 0<=a<=1 and 0<=b<=1
        if a:T[frozenset((A,v))]=a
        if b:T[frozenset((B,v))]=b
    M=dict(m);M[i]={A:F(1),B:F(1)};return M,T
def delete(m,t,i):
    A,B=(i,'A'),(i,'B');M={j:r for j,r in m.items() if j!=i};V=[x for r in M.values() for x in r];T={}
    g=lambda x,y:t.get(frozenset((x,y)),F(0))
    for k,x in enumerate(V):
        for y in V[:k]:
            if x[0]!=y[0]:
                c=1-(1-g(x,y))*(1-g(x,A)*g(y,B)-g(x,B)*g(y,A))
                if c:T[frozenset((x,y))]=c
    return M,T
def isnested(m,t,H):
    H=list(H)
    vs={v for p in t for v in p if any(h in p for h in H)}-set(H)
    rows=[tuple(t.get(frozenset((h,v)),F(0)) for v in vs) for h in H]
    return all(all(a>=b for a,b in zip(p,q)) or all(a<=b for a,b in zip(p,q)) for p in rows for q in rows)
def info(m,t,i):
    mass={x:v for r in m.values() for x,v in r.items()};c={}
    for p,s in t.items():
        a,b=tuple(p)
        if b[0]==i:a,b=b,a
        if a[0]==i:c[b[0]]=c.get(b[0],0)+mass[a]*mass[b]*s
    return c
st={'nested':0,'one':0,'two':0,'del':0,'third':0};minz=9
for _ in range(1500):
    n=random.choice((4,5)) ;d=2 if n==5 else random.choice((1,2,3));R=list(range(n))
    want={i:random.choice('nnpx') for i in R}
    # random row graph of low degree unless nested
    E=set()
    for i in R:
        for j in R:
            if i<j and random.random()<.7:
                if all(want[k]!='p' or sum(k in q for q in E)<2 for k in(i,j)):E.add((i,j))
    ne=[i for i in R if want[i]=='n'];HH={i:[{(i,a) for a in range(d)},{(i,a) for a in range(d,2*d)}] for i in ne}
    m={i:{(i,a):F(1,d) for a in range(2*d)} for i in R};t={};deg={}
    P=[((i,a),(j,b)) for i,j in E for a in range(2*d) for b in range(2*d)]*2;random.shuffle(P)
    for u,v in P:
        k=frozenset((u,v))
        if k in t or deg.get(u,0)>=d or deg.get(v,0)>=d:continue
        t[k]=F(1)
        if all(isnested(m,t,h) for i in {u[0],v[0]}&set(ne) for h in HH[i]):deg[u]=deg.get(u,0)+1;deg[v]=deg.get(v,0)+1
        else:del t[k]
    kind={}
    for i in R:
        c=info(m,t,i)
        ks=(['nested'] if i in ne else [])+(['one'] if len(c)<=1 else [])+(['two'] if len(c)==2 and max(c.values())<=1 else [])
        if ks:kind[i]=random.choice(ks)
    z=Z(m,t);todo=list(kind);random.shuffle(todo);done=[]
    while todo:
        i=todo.pop();before={j:info(m,t,j) for j in todo}
        m,t=average(m,t,i,kind[i],HH.get(i));done.append(i);st[kind[i]]+=1
        z2=Z(m,t);assert z2<=z and load(m,t)<=1;z=z2
        for j in todo:
            assert info(m,t,j)==before[j]
            if j in ne:assert all(isnested(m,t,h) for h in HH[j])
    while done and len(m)>1:
        i=done.pop();m,t=delete(m,t,i);z2=Z(m,t);assert z2<=z and load(m,t)<=1;z=z2;st['del']+=1
    assert z>=2;minz=min(minz,z)
print('4.2 + 2.2',st,'min final Z',float(minz),flush=True)
# 5.1 : removal step on unequal masses
def M_row_labels(M): return {x for r in M.values() for x in r}
c=0;j=0
for _ in range(4000):
    n=random.choice((3,4));d=random.choice((1,2,3)) if n==3 else 2;J=random.sample(range(n),random.randint(1,n-1))
    # quotient: twins as blocks
    m={i:{(i,a):F(1,d) for a in range(2*d)} for i in range(n)};t={};deg={x:0 for r in m.values() for x in r}
    unit={}
    for i in range(n):
        if i in J:
            unit[i]=[[(i,a) for a in range(d)]]+[[(i,a)] for a in range(d,2*d)]
        else:unit[i]=[[(i,a)] for a in range(2*d)]
    P=[(u,v) for i in range(n) for k in range(i) for u in unit[i] for v in unit[k]];random.shuffle(P)
    P.sort(key=lambda p:-(len(p[0])*len(p[1])>1)*random.random())
    for u,v in P:
        if all(deg[x]+len(v)<=d for x in u) and all(deg[y]+len(u)<=d for y in v) and random.random()<.95:
            for x in u:
                deg[x]+=len(v)
                for y in v:t[frozenset((x,y))]=F(1)
            for y in v:deg[y]+=len(u)
    ch={i:set(unit[i][0]) for i in J};z=Z(m,t);k=n-len(J);tt=0
    # joined pairs
    for a in list(ch):
        for b in list(ch):
            if a<b and a in ch and b in ch and frozenset((min(ch[a]),min(ch[b]))) in t:
                A,B=ch.pop(a),ch.pop(b);tt+=1
                new={**{x:w for x,w in m[a].items() if x not in A},**{x:w for x,w in m[b].items() if x not in B}}
                m={i:r for i,r in m.items() if i not in(a,b)};nm={x:(('m',a),)+x for x in new}
                f=lambda x:nm.get(x,x);keep=set(new)|{x for r in m.values() for x in r}
                t={frozenset(map(f,p)):s for p,s in t.items() if all(x in keep for x in p) and not all(x in new for x in p)}
                m[('m',a)]={nm[x]:w for x,w in new.items()}
                assert sum(m[('m',a)].values())==2
                z2=Z(m,t);assert z2<=z and load(m,t)<=1;z=z2;j+=1
    while ch and len(m)>1:
        r=random.choice(list(ch));A=ch.pop(r);B=[x for x in m[r] if x not in A];N=nb(t);a0=min(A)
        assert all(N.get(x,set())==N.get(a0,set()) for x in A)
        S=N.get(a0,set());M={}
        for i,row in m.items():
            if i==r:continue
            q={}
            for y,w in row.items():
                if y in S:
                    for h in B:q[(i,(y,h))]=w*m[r][h]
                else:q[y]=w
            assert sum(q.values())==2;M[i]=q
        T={p:s for p,s in t.items() if not any(x in S or x in m[r] for x in p)}
        for i,row in M.items():
            for y in row:
                if len(y)==2 and isinstance(y[1],tuple) and y not in m[i]:
                    h=y[1][1]
                    for v in N.get(h,()):
                        if v in M_row_labels(M) and not(v in M[i]):T[frozenset((y,v))]=F(1)
        m,t=M,T;z2=Z(m,t);assert z2<=z and load(m,t)<=1;z=z2;c+=1
        N=nb(t)
        for q in ch.values():
            x0=min(q);assert all(N.get(x,set())==N.get(x0,set()) for x in q) and not any(N.get(x,set())&w for w in ch.values() for x in q)
    assert z>=2
print('5.1 removals',c,'joined',j,'ok')
