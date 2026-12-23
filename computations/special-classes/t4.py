# twin-half elimination, exact: Z' <= Z, loads, twins survive
import random
from fractions import Fraction as F
random.seed(4)
def Z(rows,mass,adj):
    R=list(rows.values())
    def rec(i,ch,w):
        if i==len(R): return w
        return sum((rec(i+1,ch+[v],w*mass[v]) for v in R[i] if not any(v in adj[c] for c in ch)),F(0))
    return rec(0,[],F(1))
def elim(rows,mass,adj,r,A):
    B=[v for v in rows[r] if v not in A]; S=set(adj[next(iter(A))]); row={v:i for i in rows for v in rows[i]}
    N={};nm={}; par={}
    for i in rows:
        if i==r: continue
        N[i]=[]
        for y in rows[i]:
            for h in (B if y in S else [None]):
                c=(y,h);N[i].append(c);nm[c]=mass[y]*(mass[h] if h is not None else 1);par[c]=(y,h,i)
    na={c:set() for c in nm}
    for c in nm:
        for e in nm:
            if c<e if False else par[c][2]==par[e][2]: continue
            (y,h,i),(z,g,j)=par[c],par[e]
            if z in adj[y] or (h is not None and z in adj[h]) or (g is not None and y in adj[g]): na[c].add(e);na[e].add(c)
    return N,nm,na
tests=0;mn=9;nz=0
for t in range(1500):
    d=random.choice((1,2,2,3)); n=random.randint(3,5 if d<3 else 4); J=random.randint(1,n)
    rows={i:[(i,a) for a in range(2*d)] for i in range(n)}; mass={v:F(1,d) for i in rows for v in rows[i]}; adj={v:set() for v in mass}
    half={i:set(rows[i][:d]) for i in range(J)}
    for i in range(J):
        c=[v for j in rows if j!=i for v in rows[j] if not adj[v] and not(j<J and v in half[j])]
        random.shuffle(c)
        for v in c[:random.randint(0,d)]:
            for a in half[i]: adj[a].add(v);adj[v].add(a)
    free=[v for v in mass if not(v[0]<J and v[1]<d)]
    E=[(u,v) for u in free for v in free if u<v and u[0]!=v[0]];random.shuffle(E)
    for u,v in E:
        if len(adj[u])<d and len(adj[v])<d: adj[u].add(v);adj[v].add(u)
    z0=Z(rows,mass,adj);cur=(rows,mass,adj);H=dict(half)
    H={i:set(s) for i,s in half.items()}
    while H and len(cur[0])>1 and sum(map(len,cur[0].values()))<60:
        r=next(iter(H));A=H.pop(r);new=elim(*cur,r,A);z1=Z(*cur);z2=Z(*new) if sum(map(len,new[0].values()))<60 else None
        if z2 is None:break
        assert z2<=z1;tests+=1;nz+=z2<z1
        for i in new[0]: assert sum(new[1][c] for c in new[0][i])==2
        for c in new[1]: assert sum(new[1][e] for e in new[2][c])<=1
        for i in H:
            h={(v,None) for v in H[i]};assert h<=set(new[0][i]);assert len({frozenset(new[2][c]) for c in h})==1;H[i]=h
        cur=new
    assert z0>=2; mn=min(mn,z0)
print('eliminations',tests,'strict',nz,'min Z',mn)
