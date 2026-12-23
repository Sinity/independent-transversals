# exact scalar inequality for length 3 on random rational middle data: K>=claimed, and the vertex inequality
import random
from fractions import Fraction as F
random.seed(5); bad=0;N=0
for _ in range(20000):
    d=random.randint(1,5);q=2*d
    # row i (q labels), P,Q,row j ; link i-P , P-Q , Q-j, degrees in P,Q at most d; labels of i at most d
    L=[[[0]*q for _ in range(q)] for _ in range(3)]
    deg=[[0]*q for _ in range(4)]
    order=[(s,a,b) for s in range(3) for a in range(q) for b in range(q)]
    wt=[random.random() for _ in range(3)]
    order.sort(key=lambda z:random.random()*wt[z[0]])
    for s,a,b in order:
        if deg[s][a]<d and deg[s+1][b]<d and random.random()<.97: L[s][a][b]=1;deg[s][a]+=1;deg[s+1][b]+=1
    al=F(sum(map(sum,L[0])),q*d);be=F(sum(map(sum,L[2])),q*d);A=al+be
    for a in range(q):
        s=F(sum(L[0][a]),d);Ps=[x for x in range(q) if not L[0][a][x]]
        for b in range(q):
            t=F(sum(L[2][y][b] for y in range(q)),d);Qs=[y for y in range(q) if not L[2][y][b]]
            K=F(sum(1-L[1][x][y] for x in Ps for y in Qs),d*d)
            if A>1: lo=2-s-t+(A-1)/2*s*t
            else:
                w=1-A; D=lambda s:s*min(w,1-s)/2; lo=2-s-t-D(s)-D(t)
            N+=1; bad+=K<lo
print('segments',N,'violations',bad)
bad=0
for _ in range(20000):
    m=random.randint(1,4); c=[random.randint(0,6) for _ in range(m+1)]; S=sum(c) or 1; s=[F(x,S) for x in c[:m]]
    w=[F(random.randint(0,6),6) for _ in s]; D=[x*min(v,1-x)/2 for x,v in zip(s,w)]; r=[D[e]/(1-s[e]) if s[e]<1 else F(0) for e in range(m)]
    z=[F(random.randint(0,6),6) for _ in s]
    l=F(1)
    for e in range(m): l*=1-z[e]*(s[e]+D[e])
    def disc(x):
        p=F(1)
        for e in range(m):
            if e!=x:p*=1-r[e]
        return p
    R=(1-sum(s))*disc(None)+sum(s[e]*(1-z[e])*disc(e) for e in range(m)); bad+=l<R
print('vertex inequality violations',bad)
