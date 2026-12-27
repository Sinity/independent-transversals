"""Enumeration tests of the analytic steps in paper/soft-ring.pdf (floats, evidence only).
Usage: python3 soft_stress.py SEED COUNT. Prints the least slack found for each statement.
Tests on explicit finite systems, with marks split off as separate labels:
 T1 (15)  A >= b + 2 d_2 (1-s) for arbitrary marks p and deficits
 T2 (11)  A* >= A_0 + e^{-bL}[(b-d2)(1-s) + K U2/c sum u_i u_j]   (freed marks, deficits, H)
 T3 (12)  A - A* >= gamma v chi/c^2 * sum over (marked x, other end w)
 T4 (13), (18)  G'(r) >= gain (early) or -(M/r) V S (late)
 T5 Theorem 1  log F/R_n >= .062 u D + .0003 u^2 S
"""
import random, itertools, sys
from math import sqrt, exp, log
rnd = random.Random(int(sys.argv[1])); TR = int(sys.argv[2])
worst = {}
def rec(n, x):
    if x < worst.get(n, 9e9): worst[n] = x
def dl(v,r,m): return sqrt(v)*r**(2*m+1)*(1-r*r)/(1-r**(2*m+2))
def tl(w,b,g,M,s,e0):
    t=0; f=1/2 if s==2 else 1/6
    for k in range(s,18):
        t+=max(0,w*b**k-(-g)**k)*f*M**(k-e0); f/=k+1
    return t
def par(v,r):
    q=sqrt(v); c=q*(r+1/r); be=q*r; a=1-be; ga=v-be; C=c-2*be; L=1/C; d1,d2=dl(v,r,1),dl(v,r,2)
    K=.5*(ga**2-(a+d2)*be**2-v*(1+r*r)*d2)-tl(a,be,ga,L,3,2)-d2*be**3*L/(6*(1-be*L/4))
    ep=0
    for _ in range(200):
        M=1/(C-2*ep); ep=1.0001*tl(a-ep,be+ep,ga-ep,M,2,1)/(C-ep)
        if ep>ga: return None
    M=1/(C-2*ep)
    return dict(v=v,r=r,c=c,z=c-2,be=be,a=a,ga=ga,C=C,L=L,d1=d1,d2=d2,K=K,ep=ep,b=a-ep,M=M)
def early(p): return p['K']>0 and (p['be']-p['d2'])*exp(-p['be']*p['L'])>=2*p['d2'] and (p['be']-p['d2'])*p['C']>=p['K']/p['c']
def lossV(p):
    v,r,be,a,ga,M,c,C,ep=(p[k] for k in ('v','r','be','a','ga','M','c','C','ep'))
    g0=be*M/(1+be*M); T=tl(a,be,ga,M,3,2); V=0; best=0
    for m in range(2,40):
        d,D=dl(v,r,m),dl(v,r,m-1); U=1/(C+D)
        K=max(0,.5*((a+d)*be*be-ga*ga)+(v*(1+r*r)*D/2 if m>2 else 0)+(1-2/m)*(T+d*be**3*M/(6*(1-be*M/4))))
        V=2*g0*V+(K*M*M+(be*g0*(M-U)*(ep+D) if m>2 else 0))/(1+be*U); best=max(best,V)
    return best

def system(n):
    mu=[]
    for _ in range(n):
        w=[rnd.choice([1,1,1,2,3]) for _ in range(rnd.choice([1,2,2,2,3,4]))]; mu.append([2*x/sum(w) for x in w])
    c={}; hard=rnd.random()<.6; dens=rnd.choice([.3,.5,.8])
    for i,j in itertools.combinations(range(n),2):
        c[i,j]=[[(1. if hard else rnd.random()) if rnd.random()<dens else 0. for _ in mu[j]] for _ in mu[i]]
    if rnd.random()<.35:   # perturbed ring
        mu=[[1.,1.] for _ in range(n)]; t=rnd.choice([0,0,.1,.3])
        for i,j in list(c):
            m=c[i,j]=[[rnd.random() for _ in range(2)] for _ in range(2)]
            for x in range(2):
                for y in range(2):
                    base=1. if (j==i+1 and (x,y)==(1,0)) or (i==0 and j==n-1 and n>2 and (x,y)==(0,1)) else 0.
                    m[x][y]=(1-t)*base+t*m[x][y]
    return mu,c
def cap(mu,c):
    n=len(mu)
    g=lambda i,j,x,y: c[i,j][x][y] if i<j else c[j,i][y][x]
    ld=lambda i,x: sum(mu[j][y]*g(i,j,x,y) for j in range(n) if j!=i for y in range(len(mu[j])))
    for t in range(40):
        f=[[min(1.5 if t<35 else 1,1/max(ld(i,x),1e-9)) for x in range(len(mu[i]))] for i in range(n)]
        for (i,j),m in c.items():
            for x in range(len(mu[i])):
                for y in range(len(mu[j])): m[x][y]=min(1.,m[x][y]*min(f[i][x],f[j][y]))
    s=max([ld(i,x) for i in range(n) for x in range(len(mu[i]))]+[1.])
    for m in c.values():
        for row in m:
            for y in range(len(row)): row[y]/=s
    return g
def Zsum(rows, vac, mass, g, v, wt=None):
    """sum over partial selections; rows list; mass[i][x]; wt[i][x] multiplies"""
    def go(k, chosen):
        if k==len(rows): return 1.
        i=rows[k]; t=vac[i]*go(k+1,chosen)
        for x,mm in enumerate(mass[i]):
            if mm==0: continue
            f=mm*(wt[i][x] if wt else 1.)
            for j,y in chosen: f*=1-v*g(i,j,x,y)
            if f: t+=f*go(k+1,chosen+[(i,x)])
        return t
    return go(0,[])
for _ in range(TR):
    n=rnd.choice([3,3,4,4,5]); mu,c=system(n); g=cap(mu,c)
    lab=[(i,x) for i in range(n) for x in range(len(mu[i]))]
    u={(i,x):[sum(mu[j][y]*g(i,j,x,y) for y in range(len(mu[j]))) if j!=i else 0. for j in range(n)] for i,x in lab}
    D=sum(mu[i][x]*(1-sum(u[i,x])) for i,x in lab)
    S=sum(mu[i][x]*(sum(u[i,x])**2-sum(t*t for t in u[i,x])) for i,x in lab)
    v=rnd.choice([.1,.3,.5,.65,.72,.72,.72]); rho=(1-sqrt(1-v))/sqrt(v)
    r=rho*rnd.choice([1,.999,.95,.9,.85,.8,.75,.7,.5,.3]); p=par(v,r); R=range(n)
    # T5
    F=Zsum(list(R),[0]*n,mu,g,v); s_=sqrt(1-v); Rn=(1+s_)**n+(1-s_)**n
    rec('T5',log(F/Rn)-.062*v*D-.0003*v*v*S)
    # T4
    z=p['z']; Q=Zsum(list(R),[z]*n,mu,g,v); Bi=[Q/Zsum([j for j in R if j!=i],[z]*n,mu,g,v) for i in R]
    B0=p['C']+2*dl(v,r,n-1); G=p['C']/(r*B0)*sum((x-B0)/x for x in Bi)
    ea=early(p)
    if ea:
        A=(p['be']-p['d2'])*exp(-p['be']*p['L'])-p['d2']; U2=1/(p['C']+p['d1']); a,L,ga,c_=p['a'],p['L'],p['ga'],p['c']
        P0=exp(-p['be']*L)*p['K']*U2/c_; chi=min(a/((1+L/a)*(1+v*L/a)),1/((2+L)*(1+v*L))); E0=ga*v*chi/c_**2
        BB=p['C']+2*p['d2']; rec('T4e',G-p['C']/(r*BB)*(A/c_*D+(P0+E0)/(BB+2*(P0+E0))*S))
    if r<=rho: rec('T4l',G+p['M']/r*lossV(p)*S)
    # marks from an outside label with a fraction p(x); random deficits
    rows=list(range(1,n)); m=n-1; y=rnd.randrange(len(mu[0]))
    pr={i:[g(0,i,y,x) for x in range(len(mu[i]))] for i in rows}
    if rnd.random()<.3:   # arbitrary marks instead
        pr={i:[rnd.random()*rnd.choice([0,1]) for _ in mu[i]] for i in rows}
        s=sum(mu[i][x]*pr[i][x] for i in rows for x in range(len(mu[i])))
        if s>1: pr={i:[t/s for t in w] for i,w in pr.items()}
    keep={i:[rnd.choice([1,1,1,.5,0]) if rnd.random()<.4 else 1. for _ in mu[i]] for i in rows}
    # deleted mass comes from marked and unmarked parts alike
    M_={i:[mu[i][x]*keep[i][x] for x in range(len(mu[i]))] for i in rows}
    bd={i:2-sum(M_[i]) for i in rows}
    ui={i:sum(M_[i][x]*pr[i][x] for x in range(len(mu[i]))) for i in rows}; s=sum(ui.values())
    split=sum(ui[i]*ui[j] for i in rows for j in rows if i!=j)
    # freed system: labels x -> unmarked x, plus one free marked label per row
    mass={i:[M_[i][x]*(1-pr[i][x]) for x in range(len(mu[i]))]+[ui[i]] for i in rows}
    gf=lambda i,j,x,yy: 0. if x==len(mu[i]) or yy==len(mu[j]) else g(i,j,x,yy)
    for aa,name in ((p['a'],'a'),(p['b'],'b')):
        vac={i:p['z']+aa*bd[i] for i in rows}
        wt={i:[1-v*t for t in pr[i]] for i in rows}
        A=Zsum(rows,vac,M_,g,v,wt)/Zsum(rows,vac,M_,g,v)
        wf={i:[1.]*len(mu[i])+[1-v] for i in rows}
        Af=Zsum(rows,vac,mass,gf,v,wf)/Zsum(rows,vac,mass,gf,v)
        rec('T1',min(A,Af)-p['b']-2*p['d2']*(1-s))
        if name=='a':
            e=sum(mass[i][x]*mass[j][w]*g(i,j,x,w) for i in rows for j in rows if i<j for x in range(len(mu[i])) for w in range(len(mu[j])))
            j_=m-sum(bd.values())-e; P=1.
            for i in rows: P*=max(0,1-bd[i])
            H=min(1,max(0,j_))*P; A0=p['a']+dl(v,r,m)*H
            if ea and m>=2:
                rec('T2',Af-A0-exp(-p['be']*p['L'])*((p['be']-p['d2'])*(1-s)+p['K']*U2/p['c']*split))
                if all(abs(t)<1e-12 for t in bd.values()):
                    pairs=0.
                    for i in rows:
                        for x in range(len(mu[i])):
                            for k in rows:
                                if k!=i: pairs+=M_[i][x]*pr[i][x]*sum(M_[k][w]*g(i,k,x,w) for w in range(len(mu[k])))
                    rec('T3',A-Af-E0*pairs)
for k in sorted(worst): print(k,f"{worst[k]:.3e}")
assert min(worst.values()) > -1e-9
