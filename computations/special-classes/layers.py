import random,itertools,math,time
from math import log
L2=log(2)
def lg(x): return log(x) if x>1e-12 else -1e9
def G(e,f):
    if f<=1: return .5*lg(2-e)+.5*lg(2-e-f)
    return (lg(2-e)+lg(2-e-f))/3+(lg(1-e)+lg(3-e-f))/6
def g(k): return G(0,k)
# (1) analytic inequalities on a grid
w=[9]*5
for a in range(1,400):
    k=a/200
    if k>=2: break
    gk=g(k)
    for i in range(0,41):
        for j in range(0,41-i):
            e=k*i/40; f=k*j/40
            w[0]=min(w[0],G(e,f)-(L2-e/k*(L2-lg(2-k))-f/k*(L2-gk)))
    w[1]=min(w[1],2*gk-lg(4-2*k))
print("min G-linear, 2g-log(4-2k):",w[:2])
# (2) mean over orders >= G(e,f), random x
random.seed(1)
def meanlog(e,x):
    s=0;c=0
    m=len(x)
    for p in itertools.permutations(range(m+1)):
        t=e
        for q in p:
            if q==m: break
            t+=x[q]
        s+=lg(2-t);c+=1
    return s/c
wm=9
for _ in range(4000):
    m=random.randint(1,5); x=[random.random()**random.choice([.2,1,3]) for _ in range(m)]
    if random.random()<.3: x[0]=1.0
    f=sum(x)
    if f>=1.98: continue
    e=random.random()*(1.98-f); wm=min(wm,meanlog(e,x)-G(e,f))
print("min mean-G:",wm)
# (3) systems
def count(n,s,adj):
    def rec(i,forb):
        if i==n: return 1
        return sum(rec(i+1,forb|adj[i*s+a]) for a in range(s) if not forb>>(i*s+a)&1)
    return rec(0,0)
def Dm(n,d,adj):
    s=2*d; mask=(1<<s)-1
    return [[0 if i==j else max(bin(adj[j*s+a]>>(i*s)&mask).count('1') for a in range(s))/d for i in range(n)] for j in range(n)]
def layers(D,n,k):
    R=set(range(n)); out=[]
    while R:
        B={i for i in R if sum(D[j][i] for j in R)<=k+1e-9}
        if not B: return None
        out.append(B); R-=B
    return out[::-1]
def degen(D,n):
    R=set(range(n)); k=0
    while R:
        i=min(R,key=lambda i:sum(D[j][i] for j in R)); k=max(k,sum(D[j][i] for j in R)); R.remove(i)
    return k
def bound(D,n,k):
    ls=layers(D,n,k); prev=set(); E=F=0; S=0
    for B in ls:
        for i in B:
            e=sum(D[j][i] for j in prev); f=sum(D[j][i] for j in B); E+=e;F+=f; S+=G(e,f)
        prev|=B
    return S, n*L2-E/k*(L2-lg(2-k))-F/k*(L2-g(k)), ls
def rnd():
    n=random.randint(3,6); d=random.randint(1,3 if n<6 else 2); s=2*d; adj=[0]*(n*s); deg=[0]*(n*s)
    dens=random.random(); mode=random.random()
    P=[(u,v) for u in range(n*s) for v in range(u) if u//s!=v//s]; random.shuffle(P)
    hub=random.random()<.4; ok={(i,j):random.random()<dens for i in range(n) for j in range(n)}
    for u,v in P:
        i,j=u//s,v//s
        if hub and j!=0 and random.random()<.8: continue
        if mode<.6 and not ok[i,j]: continue
        if mode>=.6 and random.random()>dens: continue
        if deg[u]<d and deg[v]<d: adj[u]|=1<<v;adj[v]|=1<<u;deg[u]+=1;deg[v]+=1
    return n,d,adj
def ring(n,d,cut=0,path=False):
    s=2*d; adj=[0]*(n*s)
    for i in range(n-(1 if path else 0)):
        j=(i+1)%n
        for a in range(d):
            for b in range(d):
                if i==n-1 and (a+b)%d<cut: continue
                u=i*s+a; v=j*s+d+b; adj[u]|=1<<v; adj[v]|=1<<u
    return n,d,adj
T=time.time(); st=dict(sys=0,used=0,hyp31=0,beatLM=0,lossLM=0); wN=9;wS=9;wl=9
def check(sys_,name=None):
    global wN,wS,wl
    n,d,adj=sys_; D=Dm(n,d,adj); N=count(n,2*d,adj); z=log(N/d**n); st['sys']+=1; k0=degen(D,n)
    if name: print(name,"N/d^n",round(N/d**n,3),"c",[round(sum(D[j][i] for j in range(n)),2) for i in range(n)],"k0",k0,end=' ')
    if k0>=1.999:
        if name: print("no k<2: theorem void")
        return
    st['used']+=1
    c=max(sum(D[j][i] for j in range(n)) for i in range(n)); st['hyp31']+= c<=1.58
    best=-9
    for k in {max(k0,.01),max(k0,1.),(k0+2)/2*.999, 1.9 if k0<1.9 else k0, c if c<1.99 and c>.01 else max(k0,.01)}:
        S,l,ls=bound(D,n,k); wN=min(wN,z-S); wl=min(wl,S-l); best=max(best,S)
        # exact mean over orders inside layers of sum log(2-S_i)
        prev=set(); m=0
        for B in ls:
            for i in B: m+=meanlog(sum(D[j][i] for j in prev),[D[j][i] for j in B if j!=i])
            prev|=B
        wS=min(wS,m-S)
    # symmetrised comparison with Lin-Mudrock 2nd inequality at the same k
    X=[[max(D[i][j],D[j][i]) for j in range(n)] for i in range(n)]; kk=degen(X,n)
    if .01<kk<1.99:
        S,l,_=bound(X,n,kk); q=sum(map(sum,X))/2; lm=n*L2-q/kk*(L2-lg(2-kk))
        st['lossLM']+= l<lm-1e-9; st['beatLM']+= l>lm+1e-9
    if name: print("our bound/d^n",round(math.exp(best),3))
for n in (3,4,5,6): check(ring(n,1),f"ring{n},d1"); 
check(ring(4,2),"ring4,d2"); check(ring(4,2,1),"ring4 weakened"); check(ring(4,3,1),"ring4,d3 weakened"); check(ring(6,1,0,True),"path6,d1"); check(ring(4,2,0,True),"path4,d2")
# star d=2: hub row 0, four leaves, one label of leaf j joined to hub labels j,j+1
adj=[0]*20
for j in range(4):
    for h in (j,(j+1)%4): adj[4*(j+1)]|=1<<h; adj[h]|=1<<(4*(j+1))
check((5,2,adj),"star d2")
while time.time()-T<50: check(rnd())
print(st,"min logN-bound",wN,"min mean-bound",wS,"min G-linear",wl)
