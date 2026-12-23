"""Test of the proof of Theorem 1.2, with exact fractions. It is a test for slips, not part of the proof.
Usage: python3 test_structure.py [SEED] [SYSTEMS]
It makes random systems with 3 to 40 rows, many of them near unions of rings and pairs, builds the system R as in
Section 3, and checks (3.1), the sum of the d_ij, (3.3), the two big rows, the degrees and n/4-K <= 192X."""
import random,sys,itertools as I,math
from fractions import Fraction as F
seed,large=(int(sys.argv[k]) if len(sys.argv)>k else d for k,d in ((1,1),(2,300)))
rnd=random.Random(seed); H=F(1,2); stat={}; worst={}
def chk(name,ok,val=None):
    s=stat.setdefault(name,[0,0]); s[0]+=1; s[1]+=not ok
    if val is not None: worst[name]=max(worst.get(name,val),val)
def system(n,W,kind):
    """every row has W labels of weight 1/W; returns N[i][a] = set of labels in conflict"""
    N={(i,a):set() for i in range(n) for a in range(W)}; cap=W//2
    def put(x,y):
        if y not in N[x] and len(N[x])<cap and len(N[y])<cap: N[x].add(y);N[y].add(x)
    keep=1 if rnd.random()<.3 else rnd.choice([.8,.95,.99])
    if kind=='ring':
        order=list(range(n)); rnd.shuffle(order); cuts=[0]
        while n-cuts[-1]>8 and rnd.random()<.6: cuts.append(cuts[-1]+rnd.choice([2,3,4,5]))
        cuts.append(n)
        for a,b in zip(cuts,cuts[1:]):
            c=order[a:b]
            if len(c)==2:
                for s in range(W):
                    for t in range(cap):
                        if rnd.random()<keep: put((c[0],s),(c[1],(s+t)%W))
            elif len(c)>2:
                for k in range(len(c)):
                    for s in range(cap):
                        for t in range(cap,W):
                            if rnd.random()<keep: put((c[k],s),(c[(k+1)%len(c)],t))
    extra=rnd.choice([0,3,30,300]) if kind=='ring' else 4000
    V=list(N)
    for _ in range(extra):
        x,y=rnd.choice(V),rnd.choice(V)
        if x[0]!=y[0]: put(x,y)
    return N
def loads(N,n,W): # p[x][j]
    p={}
    for x,S in N.items():
        d={}
        for y in S: d[y[0]]=d.get(y[0],0)+F(1,W)
        p[x]=d
    return p
prod=lambda it:math.prod(it,start=F(1))
def clear(N,n,W): p=loads(N,n,W); return [sum(prod(1-q for q in p[i,a].values()) for a in range(W))/W for i in range(n)]
for _ in range(large):
    n=rnd.randint(3,40); W=rnd.choice([4,8,12]); N=system(n,W,rnd.choice(['ring','ring','ring','any'])); p=loads(N,n,W); P=clear(N,n,W); X=sum(P)-F(n,2); main={}
    for x in N:
        s=sum(p[x].values(),F(0)); g=prod(1-q for q in p[x].values())-H; m1=max(p[x].values(),default=F(0)); chk('(3.1) one label',(H-s)+2*(s-m1)<=12*g)
        main[x]=max(p[x],key=lambda j:(p[x][j],-j)) if p[x] else (x[0]+1)%n
    w={};M={};ker={}
    for x in N: w[x[0],main[x]]=w.get((x[0],main[x]),F(0))+F(1,W)
    for x in N:
        for y in N[x]:
            if main[x]==y[0] and main[y]==x[0]: M[x[0],y[0]]=M.get((x[0],y[0]),F(0))+F(1,W*W); ker.setdefault((x[0],y[0]),set()).add((x,y))
    z=F(0); gM=lambda i,j:M.get((i,j),z); dl=lambda i,j:w.get((i,j),z)/2-gM(i,j); prs=set(w)|{(j,i) for i,j in w}
    T=sum(dl(i,j) for i,j in prs); chk('sum of d_ij <= 12X',T<=12*X); th=[z]*n
    for i,j in prs:
        th[i]+=dl(i,j)+dl(j,i); q=gM(i,j); chk('(3.3) two rows',dl(i,j)>=0 and max(z,q*(1-4*q))<=dl(i,j)+dl(j,i))
    heavy={}
    for (i,j),q in M.items():
        if q>F(5,16): assert i not in heavy; heavy[i]=j
    good=[t<F(1,16) for t in th]; big={i:[j for j in range(n) if gM(i,j)>F(1,8)] for i in range(n)}; Ho={}
    rest=[i for i in range(n) if i not in heavy]
    for i in rest:
        if good[i]:
            chk('good rows have two big partners',len(big[i])==2); j,k=big[i]; Wj=[x for x in N if x[0]==i and main[x]==j]; Wk=[x for x in N if x[0]==i and main[x]==k]; ot=[x for x in N if x[0]==i and x not in Wj and x not in Wk]; c=W//2
            pool=ot+Wj[c:]+Wk[c:]; A=Wj[:c]; Ho[i,j]=set(A+pool[:c-len(A)]); Ho[i,k]={x for x in N if x[0]==i}-Ho[i,j]
            if len(Wk)<=c: assert set(Wk)<=Ho[i,k]
    edges=[(i,j) for i in rest if good[i] for j in big[i] if i<j and j not in heavy and good[j]]; deg={}
    K=sum(gM(i,j) for i,j in heavy.items())/2
    for i,j in edges:
        K+=F(sum((x in Ho[i,j]) and (y in Ho[j,i]) for x,y in ker[i,j]),W*W)
        for r in (i,j): deg[r]=deg.get(r,0)+1
    chk('degrees at most 2',all(v<=2 for v in deg.values()))
    d=F(n,4)-K; chk('n/4-K <= 192X',d<=192*X,float(d/X) if X else 0.0)
for k,v in stat.items(): print(f'{k:34s} cases {v[0]:6d} failures {v[1]}'+(f'   largest (n/4-K)/X {worst[k]:.4f}' if k in worst else ''))
sys.exit(1 if any(v[1] for v in stat.values()) else 0)
