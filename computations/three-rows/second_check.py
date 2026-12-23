# Independent exact check of certificate.json (Lemma 6.3(a), three rows, 1/100 <= u <= 1/2), from Appendix A.2 of the paper.
import os,sys,json,itertools,random
from fractions import Fraction as F
from math import comb,factorial
J=json.load(open(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificate.json'))); LO=F(J['LO']); den=J['den']
N=11  # a1 a2 a3 | g1 g2 g3 V | t1 t2 t3 D
def con(x): return {(0,)*N:F(x)} if x else {}
def var(i): return {tuple(int(j==i) for j in range(N)):F(1)}
def add(*ps):
    r={}
    for p in ps:
        for m,c in p.items():
            r[m]=r.get(m,0)+c
            if not r[m]: del r[m]
    return r
def sc(p,k): return {m:c*k for m,c in p.items()} if k else {}
def mul(p,q):
    r={}
    for m,c in p.items():
        for n,d in q.items():
            k=tuple(map(sum,zip(m,n))); r[k]=r.get(k,0)+c*d
    return {m:c for m,c in r.items() if c}
def prod(*ps):
    r=con(1)
    for p in ps: r=mul(r,p)
    return r
def sub(p,q): return add(p,sc(q,-1))
def quantities(a,c,u,D,t,add,mul,sc,con,sub,prod):
    one=con(1); S=range(3)
    p=[add(u,a[i],c[i]) for i in S]; h=[sub(c[i],sc(mul(c[i],c[i]),F(1,2))) for i in S]
    w=[add(D,t[i]) for i in S]; K=sub(add(*w),D)
    Z=add(sub(sub(one,u),prod(*a)),*[mul(a[i],c[i]) for i in S],K)
    goal=sub(Z,add(one,sc(u,F(-2,3)),sc(mul(u,u),F(1,6))))
    L=[sub(Z,mul(p[i],sub(mul(sub(con(2),a[i]),sub(one,u)),mul(sub(one,a[i]),c[i])))) for i in S]
    W=[]
    for i in S:
        j,k=[x for x in S if x!=i]
        W.append(sub(add(w[j],w[k],h[j],h[k]),mul(p[i],sub(one,p[i]))))
    P=sub(add(*[mul(add(one,a[i],c[i]),w[i]) for i in S],*[mul(w[i],w[j]) for i,j in ((0,1),(0,2),(1,2))],*h),
          add(sc(D,F(3,2)),*[mul(p[i],sub(one,p[i])) for i in S]))
    return goal,L,W,P,Z
v=[var(i) for i in range(N)]
a=v[:3]; c=[sc(x,1-LO) for x in v[3:6]]; u=sc(add(con(LO),sc(v[6],1-LO)),F(1,2)); t=v[7:10]; D=v[10]
goal,L,W,P,Z=quantities(a,c,u,D,t,add,mul,sc,con,sub,prod)
def perm(p,s):          # rows permuted in a, g, t together
    r={}
    for m,x in p.items():
        n=list(m)
        for b in (0,3,7):
            for i in range(3): n[b+s[i]]=m[b+i]
        r[tuple(n)]=r.get(tuple(n),0)+x
    return r
def homog(p):           # multiply by powers of a1+a2+a3 = 1 and g1+g2+g3+V = 1
    da=max(sum(m[:3]) for m in p); dg=max(sum(m[3:7]) for m in p); r={}
    def comps(n,k):
        if k==1: yield (n,); return
        for i in range(n+1):
            for q in comps(n-i,k-1): yield (i,)+q
    def mult(x):
        z=factorial(sum(x))
        for i in x: z//=factorial(i)
        return z
    for m,x in p.items():
        for e in comps(da-sum(m[:3]),3):
            for f in comps(dg-sum(m[3:7]),4):
                k=tuple(m[i]+e[i] for i in range(3))+tuple(m[3+i]+f[i] for i in range(4))+m[7:]
                r[k]=r.get(k,0)+x*mult(e)*mult(f)
    return r,da,dg
def remainder(M,L1,W1,P1):
    base={'goal':goal,'L0':L1,'W0':W1,'P':P1}; acc=[]
    for name,m,k in M:
        acc.append(sc(mul({tuple(m):F(1)},base[name]),k if name=='goal' else -k))
    s=add(*acc); sym=add(*[sc(perm(s,q),F(1,6)) for q in itertools.permutations(range(3))])
    return add(sc(goal,den),sym)
M=J['M']; assert den>0 and all(k>0 and len(m)==N and min(m)>=0 for _,m,k in M)
assert all(perm(goal,q)==goal for q in itertools.permutations(range(3)))   # so the weights of goal add up to a positive factor
Q=remainder(M,L[0],W[0],P); R,da,dg=homog(Q)
print('weights',len(M),{n:sum(1 for x in M if x[0]==n) for n in ('goal','L0','W0','P')},'monomials after homogenising',len(R),'degrees',da,dg)
print('negative coefficients',sum(x<0 for x in R.values()),'zero',sum(x==0 for x in R.values()),'least positive',min(x for x in R.values() if x>0))
# the identity again at random exact points of the region, with plain numbers
rnd=random.Random(1); num=(lambda *x:sum(x),lambda x,y:x*y,lambda x,k:x*k,lambda x:F(x),lambda x,y:x-y,lambda *x:x[0]*x[1]*x[2])
def ev(p,x):
    s=F(0)
    for m,q in p.items():
        for i,e in enumerate(m):
            if e: q*=x[i]**e
        s+=q
    return s
for _ in range(20):
    A=[F(rnd.randint(1,30)) for _ in range(3)]; A=[x/sum(A) for x in A]
    G=[F(rnd.randint(1,30)) for _ in range(4)]; G=[x/sum(G) for x in G]
    T=[F(rnd.randint(0,30),60) for _ in range(4)]
    U=(LO+(1-LO)*G[3])/2; Cc=[(1-LO)*g for g in G[:3]]; assert sum(Cc)==1-2*U and F(1,100)<=U<=F(1,2)
    rhs=F(0); tot=F(den)
    for q in itertools.permutations(range(3)):
        aa=[A[i] for i in q]; cc=[Cc[i] for i in q]; tt=[T[1+i] for i in q]
        g_,L_,W_,P_,Z_=quantities(aa,cc,U,T[0],tt,*num)
        x=aa+[G[i] for i in q]+[G[3]]+tt+[T[0]]
        for name,m,k in M:
            val=F(k,6)
            for i,e in enumerate(m): val*=x[i]**e
            if name=='goal': tot+=val
            else: rhs+=val*{'L0':L_[0],'W0':W_[0],'P':P_}[name]
    assert tot*g_==rhs+ev(R,A+G+T[1:]+T[:1])==rhs+ev(Q,A+G+T[1:]+T[:1])
print('identity (den + weights) * goal = sum weights * estimates + remainder: equal at 20 random points')
# controls
bad=[list(x) for x in M]; bad=bad[:-1]; print('control, last weight dropped: negative',sum(x<0 for x in homog(remainder(bad,L[0],W[0],P))[0].values()))
half=add(P,sc(D,F(1,2))); print('control, D for 3D/2 in P (a weaker estimate): negative',sum(x<0 for x in homog(remainder(M,L[0],W[0],half))[0].values()))
flip=sub(goal,con(F(1,200))); old=goal; goal=flip; print('control, goal lowered by 1/200: negative',sum(x<0 for x in homog(remainder(M,L[0],W[0],P))[0].values())); goal=old
# a weaker form of (A.8), with K = w2+w3+t1 in place of w2+w3
WK=[add(W[0],t[0])]; print('with the weaker form of (A.8), K in place of w2+w3: negative',sum(x<0 for x in homog(remainder(M,L[0],WK[0],P))[0].values()))
# the estimates themselves, from the definitions, on random weighted graphs with sum of deficits 1 and degrees <= 1
cnt=inr=0; least=[None]*4
for seed in range(6000):
    rnd=random.Random(seed); A=[rnd.randint(0,6) for _ in range(3)]
    if sum(A)==0: continue
    A=[F(x,sum(A)) for x in A]; k=[rnd.randint(1,5) for _ in range(3)]; lab=[]
    for i in range(3):
        y=[rnd.randint(1,4) for _ in range(k[i])]; lab+=[(i,(2-A[i])*F(z,sum(y))) for z in y]
    n=len(lab); deg=[[F(0)]*3 for _ in lab]; adj=set(); pr=[(x,y) for x in range(n) for y in range(x) if lab[x][0]!=lab[y][0]]; rnd.shuffle(pr)
    for x,y in pr:
        if sum(deg[x])+lab[y][1]<=1 and sum(deg[y])+lab[x][1]<=1 and rnd.random()<.95:
            adj|={(x,y),(y,x)}; deg[x][lab[y][0]]+=lab[y][1]; deg[y][lab[x][0]]+=lab[x][1]
    row=[[x for x in range(n) if lab[x][0]==i] for i in range(3)]; mu=[l[1] for l in lab]
    p=[sum(mu[x]*deg[x][k_] for x in row[j]) for i,j,k_ in ((0,1,2),(1,2,0),(2,0,1))]
    c_=[sum(mu[x]*(1-sum(deg[x])) for x in row[i]) for i in range(3)]; U=sum(p)-2
    assert all(p[i]==U+A[i]+c_[i] for i in range(3)) and sum(c_)==1-2*U
    w=[sum(mu[x]*deg[x][(i+1)%3]*deg[x][(i+2)%3] for x in row[i]) for i in range(3)]; Dl=ZZ=F(0)
    for x in row[0]:
        for y in row[1]:
            for z in row[2]:
                s=((x,y) in adj)+((x,z) in adj)+((y,z) in adj); q=mu[x]*mu[y]*mu[z]
                if s==0: ZZ+=q
                if s==3: Dl+=q
    T=[x-Dl for x in w]; assert min(T)>=0
    g_,L_,W_,P_,Z_=quantities(A,c_,U,Dl,T,*num); assert Z_==ZZ
    if 0<=U: 
        inr+=F(1,100)<=U<=F(1,2)
        assert min(L_)>=0 and min(W_)>=0 and P_>=0 and g_>=0,(seed,L_,W_,P_,g_)
        cnt+=1
        for i,x in enumerate((min(L_),min(W_),P_,g_)): least[i]=x if least[i] is None else min(least[i],x)
print('graphs with u >= 0:',cnt,', in the range of the certificate:',inr,', least L, W, P, goal:',[float(x) for x in least])
