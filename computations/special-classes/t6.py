# item 6: (i) scalar D, (5); (ii) matrix inequality; (iii) regular bipartite graphs
import random,math,itertools
from fractions import Fraction as F
random.seed(6); lam=7/15
print('min D',min((.75*math.log(1+a)+.25*math.log(1+a/3)-2*a/3+a*a/10,a) for a in [i/1000 for i in range(1,2001)]))
def per(A):
    n=len(A); dp={0:1.0}
    for r in A:
        nd={}
        for m,v in dp.items():
            for j,x in enumerate(r):
                if not m>>j&1 and x: nd[m|1<<j]=nd.get(m|1<<j,0)+v*x
        dp=nd
    return dp.get((1<<n)-1,0)
# (1): prod s >= per(U e^{lam(1-U)}) when col sums<=2
mn=9;c=0
while c<30000:
    k=random.randint(2,5);U=[]
    for i in range(k):
        w=[random.expovariate(1)*(random.random()<.6) for _ in range(k)];s=sum(w)
        if s==0: w[random.randrange(k)]=s=1
        U.append([x/s for x in w])
    s=[sum(r[j] for r in U) for j in range(k)]
    if max(s)>2: continue
    c+=1;q=per([[x*math.exp(lam*(1-x)) for x in r] for r in U])
    if q>1e-12: mn=min(mn,math.prod(s)/q)
print('(1) min quotient',mn)
# (iii) regular bipartite: k+k rows, d-regular; circulant-permuted random by unions of perfect matchings, annealed switches; D sums on source side
def Z(k,d,adj): # adj[source label]=mask of target labels; exact
    q=2*d;tot=0
    masks=[((1<<q)-1)<<(q*j) for j in range(k)]
    def rec(i,f):
        nonlocal tot
        if i==k:
            p=1
            for m in masks:p*=q-bin(f&m).count('1')
            tot+=p;return
        for a in range(q): rec(i+1,f|adj[i*q+a])
    rec(0,0);return tot
def env(k,d,adj):
    q=2*d;D=[[max(bin(adj[i*q+a]>>(q*j)&((1<<q)-1)).count('1') for a in range(q)) for j in range(k)] for i in range(k)]
    return max(max(map(sum,D)),max(sum(r[j] for r in D) for j in range(k)))
for k,d,steps in ((2,1,200),(3,1,300),(2,2,2000),(3,2,4000),(4,2,1200),(2,3,1500),(3,3,1200),(2,4,600)):
    q=2*d;N=k*q;best=9;non=0;ch=0
    for run in range(4):
        # start: ring if run==0 else random regular
        while 1:
            adj=[0]*N
            if run<2:
                for i in range(k):
                    for a in range(q):
                        j=i if a<d else (i+1)%k
                        h=d if a>=d else 0
                        for b in range(d): adj[i*q+a]|=1<<(j*q+h+b)
                break
            ok=True
            for _ in range(d):
                p=list(range(N));random.shuffle(p)
                for t in range(200):
                    badv=[i for i in range(N) if adj[i]>>p[i]&1]
                    if not badv:break
                    i=badv[0];z=random.randrange(N);p[i],p[z]=p[z],p[i]
                else: ok=False;break
                for i in range(N):adj[i]|=1<<p[i]
            if ok:break
        cur=Z(k,d,adj)
        for it in range(steps):
            u,v=random.randrange(N),random.randrange(N)
            x=adj[u]&~adj[v];y=adj[v]&~adj[u]
            if not x or not y:continue
            a=random.choice([b for b in range(N) if x>>b&1]);b=random.choice([b for b in range(N) if y>>b&1])
            adj[u]^=(1<<a)|(1<<b);adj[v]^=(1<<a)|(1<<b)
            z=Z(k,d,adj);assert z>=2*d**(2*k)
            if env(k,d,adj)<=2*d: 
                ch+=1; r=z/(2*d**(2*k))
                if r>1: best=min(best,r)
            T=.05
            if not(z<=cur or random.random()<math.exp((math.log(cur)-math.log(z))/T)): adj[u]^=(1<<a)|(1<<b);adj[v]^=(1<<a)|(1<<b)
            else: cur=z
    print('k',k,'d',d,'systems in class',ch,'least ratio above ring',best,flush=True)
