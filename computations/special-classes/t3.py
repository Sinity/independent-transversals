# two colours: random/annealed bipartite systems, exact P; check criterion chain
import random,math,itertools
from fractions import Fraction as F
random.seed(3)
def cnt(rows,adj):
    n=len(rows)
    def rec(i,forb):
        if i==n: return 1
        return sum(rec(i+1,forb|adj[v]) for v in rows[i] if not forb>>v&1)
    return rec(0,0)
res={}
for n,d,steps,rs in ((2,2,300,4),(3,2,600,4),(4,2,600,4),(5,2,400,3),(6,2,150,2),(3,3,500,4),(4,3,300,3),(3,4,300,3),(4,4,120,2),(3,5,200,3)):
  for run in range(rs):
    q=2*d; lo=-(-2*d//5); rows=[list(range(i*q,i*q+q)) for i in range(n)]
    red=[random.randint(lo,q-lo) if run else d for _ in range(n)]
    col=lambda v:v%q<red[v//q]
    size=lambda j,c: red[j] if c else q-red[j]
    adj=[0]*(n*q)
    rm=[ [sum(1<<v for v in rows[j] if col(v)==c) for c in (False,True)] for j in range(n)]
    def ok(v): 
        if bin(adj[v]).count('1')>d: return False
        return all(2*bin(adj[v]&rm[j][not col(v)]).count('1')<=size(j,not col(v)) for j in range(n) if j!=v//q)
    def tog(u,v): adj[u]^=1<<v;adj[v]^=1<<u
    cur=cnt(rows,adj);best=cur;cr=9
    for it in range(steps*4):
        u,v=random.randrange(n*q),random.randrange(n*q)
        if u//q==v//q or col(u)==col(v): continue
        ch=[(u,v)];tog(u,v)
        for x in (u,v):
            for _ in range(9):
                if ok(x):break
                c=[y for y in range(n*q) if adj[x]>>y&1 and {x,y}!={u,v}]
                if not c:break
                y=random.choice(c);tog(x,y);ch.append((x,y))
        if ok(u) and ok(v):
            c=cnt(rows,adj); T=.2*(1-it/(4*steps))+.003
            if c<=cur or random.random()<math.exp((math.log(cur)-math.log(c))/T):
                cur=c;best=min(best,c)
                # criterion values
                G=0
                for x in range(n*q):
                    s=size(x//q,col(x))/q; U=1.
                    for j in range(n):
                        if j!=x//q: U*=1-bin(adj[x]&rm[j][not col(x)]).count('1')/size(j,not col(x))
                    G+=1/q*(-math.log(1-s)/s)*U
                A=-sum(math.log(4*(r/q)*(1-r/q)) for r in red)
                cr=min(cr,(G-A)/n)
                assert G-A>=.0118*n and cur/q**n*2**n>=math.exp((G-A)/2)-1e-9
                assert cur>=2*d**n or n<2
                continue
        for z in reversed(ch):tog(*z)
    res.setdefault((n,d),[]).append((best/(2*d**n),round(cr,4),red))
for k,v in res.items(): print(k,min(v))
