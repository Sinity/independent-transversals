"""Second exact check of the certificates for (C_4) with 6 <= n <= 27 (Theorem 8.3). Standard library only.
It was written from the description of the certificates and shares no code with check_quadruples_small.py.
Usage: python3 check_quadruples_second.py quadruples_6.json quadruples_7.json quadruples_8.json quadruples_9.json quadruples_10_27.json
The exit code is 0 if everything is right.
A term has positions 0, 1, ...; "rows" gives the row number of each position. The labels at the positions are drawn independently,
also in the same row, and different row numbers mean different rows, summed over all ways to choose them. The factors are
["c",a,b]: conflict of a and b; ["d",a,b]: 1 - conflict; ["s",a]: 1/2 - load of a.
Part 1, the identity: patterns are compared by a search for an isomorphism. E phi is expanded over sets of conflicts, with inclusion
and exclusion and the number of automorphisms. For the file with n0, n1 both sides are compared as polynomials in k = n - n0,
so this part holds for every n >= n0.
Part 2, phi <= (u)_4: for fixed h and k rows with h_i >= 1 the sum of the g(h_i) is at most k times the least concave function above g
at 2h/k. Where this is not enough ("exceptional"), the exact maximum over the integers is computed."""
import json,sys,time
from fractions import Fraction as F
from itertools import permutations
from math import comb
def need(ok,msg):
    if not ok: raise ValueError(msg)
# ---- polynomials in k as lists
def padd(a,b):
    if len(a)<len(b): a,b=b,a
    return [x+(b[i] if i<len(b) else 0) for i,x in enumerate(a)]
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def pval(a,k): return sum(x*k**i for i,x in enumerate(a))
# ---- shapes: (edges, rows) ; edges = pairs of positions, rows[p] = row of position p
def tidy(edges,rows):
    es=set(map(frozenset,edges)); used=sorted({p for e in es for p in e}); ip={p:i for i,p in enumerate(used)}; ir={}
    rw=tuple(ir.setdefault(rows[p],len(ir)) for p in used)
    return tuple(sorted(tuple(sorted(ip[p] for p in e)) for e in es)),rw
def signature(s):
    es,rw=s; n=len(rw); col=[0]*n
    for _ in range(3):
        new=[(col[p],tuple(sorted(col[a+b-p] for a,b in es if p in (a,b))),tuple(sorted(col[q] for q in range(n) if rw[q]==rw[p]))) for p in range(n)]
        names={c:i for i,c in enumerate(sorted(set(new)))}; col=[names[c] for c in new]; last=tuple(sorted(new))
    return len(es),n,max(rw,default=-1)+1,(last if es else ())
def isomaps(s,t,count=False):
    """number (or existence) of bijections of positions carrying edges to edges and equal rows to equal rows"""
    (e1,r1),(e2,r2)=s,t
    if len(e1)!=len(e2) or len(r1)!=len(r2): return 0
    E2=set(e2); n=len(r1); tot=0; m=[None]*n
    def rec(i):
        nonlocal tot
        if i==n: tot+=1; return not count
        for q in range(n):
            if q in m[:i]: continue
            if any((r1[p]==r1[i])!=(r2[m[p]]==r2[q]) for p in range(i)): continue
            if any(((p,i) in e1s)!=((min(m[p],q),max(m[p],q)) in E2) for p in range(i)): continue
            m[i]=q
            if rec(i+1): return True
            m[i]=None
        return False
    e1s=set(e1); rec(0); return tot
class Shapes:
    def __init__(s): s.b={}; s.memo={}; s.rep=[]
    def id(s,shape):
        i=s.memo.get(shape)
        if i is None:
            L=s.b.setdefault(signature(shape),[])
            for j in L:
                if isomaps(shape,s.rep[j]): i=j; break
            else: i=len(s.rep); s.rep.append(shape); L.append(i)
            s.memo[shape]=i
        return i
# ---- E phi: graphs without isolated vertices with at most 5 edges
def graphs(m):
    S=Shapes(); lev=[((),())]; out=[((),())]
    for _ in range(m):
        nx={}
        for es,rw in lev:
            v=len(rw)
            for a in range(v+1):
                for b in range(a+1,v+2):
                    if (a==v and b!=v+1) or (a<v and b>v) or (a,b) in es: continue
                    t=tidy(es+((a,b),),tuple(range(v+2))); nx[S.id(t)]=S.rep[S.id(t)]
        lev=list(nx.values()); out+=lev
    return out
def phi_coeff(g,r,j):
    """coefficient of the product over the edge set g in P_r h^j on labelled rows"""
    es,rw=g; m=len(es); deg=[sum(p in e for e in es) for p in range(len(rw))]
    stars=1 if r==0 else sum(comb(x,r) for x in deg); left=m-r
    return stars*sum((-1)**l*comb(left,l)*(m-l)**j for l in range(left+1)) if left>=0 and stars else 0
def part1(D):
    fam='n0' in D; k_=[D['n0'],1] if fam else [D['n']]; d=int(D['denominator']); need(d>0,'denominator')
    co=(lambda c:[int(x) for x in c]) if fam else (lambda c:[int(c)])
    nn=lambda i:padd(k_,[-i]); nmin=D['n0'] if fam else D['n']
    S=Shapes(); acc={}; maxrows=maxlab=maxs=0; prods=0
    def put(shape,c): i=S.id(shape); acc[i]=padd(acc.get(i,[0]),c)
    for t in D['terms']:
        rows=t['rows']; c=co(t['coeff']); R=max(rows)+1; P=len(rows)
        need(all(x>=0 for x in c),'negative coefficient'); need(sorted(set(rows))==list(range(R)),'rows'); need(len(t['factors'])==5,'five factors'); need(fam or R<=nmin,'too many rows')
        const=F(1); poly=[(F(1),[],list(rows))]; 
        for f in t['factors']:
            need(all(isinstance(p,int) and 0<=p<P for p in f[1:]),'position'); new=[]
            if f[0] in ('c','d'):
                need(len(f)==3 and rows[f[1]]!=rows[f[2]],'conflict inside a row')
                for q,es,rw in poly:
                    if f[0]=='d': new.append((q,es,rw)); q=-q
                    new.append((q,es+[(f[1],f[2])],rw))
            else:
                need(f[0]=='s' and len(f)==2,'factor')
                for q,es,rw in poly:
                    new.append((q/2,es,rw)); u=max(rw)+1        # 1/2 - sum over all rows j other than that of the label, new independent label there
                    for j in range(u+1):
                        if j!=rw[f[1]]: new.append((-q,es+[(f[1],len(rw))],rw+[j]))
            poly=new
        maxs=max(maxs,sum(f[0]=='s' for f in t['factors']))
        for q,es,rw in poly:
            prods+=1; u=max(rw)+1; sh=tidy(es,rw); l=len(set(sh[1])); maxrows=max(maxrows,u); maxlab=max(maxlab,max(rw.count(x) for x in rw))
            w=[q*x for x in c]
            for i in range(l,u): w=pmul(w,nn(i))                # rows without a factor: any of the remaining rows
            if l<=nmin: put(sh,w)
    for g in graphs(5):
        a=[0]
        for p in D['phi']:
            r,j=p['r'],p['j']; need(r in (0,2,3,4,5) and j>=0 and r+j<=5,'phi range')
            z=phi_coeff(g,r,j)
            if z: a=padd(a,[F(z*x) for x in co(p['coeff'])])
        if len(g[1])<=nmin: put(g,[-x/isomaps(g,g,True) for x in a])
    c=[F(d,16)]
    for i in range(4): c=pmul(c,nn(i))
    put(((),()),c)
    bad=sum(any(x!=0 for x in v) for v in acc.values())
    print('  part 1: terms',len(D['terms']),'products',prods,'shapes',len(acc),'different',bad,'| rows <=',maxrows,'labels in a row <=',maxlab,'slack factors <=',maxs,'| degree in k <=',max(len(v) for v in acc.values())-1)
    return bad==0
def envelope(g,n):                       # upper concave envelope of the points (x,g[x]), 1<=x<=n-1
    H=[]
    for x in range(1,n):
        while len(H)>1 and (H[-1][1]-H[-2][1])*(x-H[-1][0])<=(g[x]-H[-1][1])*(H[-1][0]-H[-2][0]): H.pop()
        H.append((x,g[x]))
    return H
def part2(D,n,exact_all=False):
    k0=n-D['n0'] if 'n0' in D else 0; d=int(D['denominator']); a={}
    for p in D['phi']: a[p['r'],p['j']]=a.get((p['r'],p['j']),0)+(pval([int(x) for x in p['coeff']],k0) if 'n0' in D else int(p['coeff']))
    exc=[]; ok=True; pairs=0; tight=[]
    for h in range(n*(n-1)//2+1):
        p=sum(c*h**j for (r,j),c in a.items() if r==0); g=[sum(c*comb(x,r)*h**j for (r,j),c in a.items() if r) for x in range(n)]; H=envelope(g,n); dp=None
        for k in range(n+1):
            if not k<=2*h<=k*(n-1): continue
            pairs+=1; u=n-k; room=d*u*(u-1)*(u-2)*(u-3)-p
            if k==0: ok&=room>=0; continue
            m=F(2*h,k); v=next((F(y0)+(m-x0)*F(y1-y0,x1-x0) for (x0,y0),(x1,y1) in zip(H,H[1:]) if x0<=m<=x1),None)
            if v is None: v=F(next(y for x,y in H if x==m))
            if k*v<=room and not exact_all: continue
            if k*v>room: exc.append((h,k))
            if dp is None:
                dp=[{0:0}]
                for q in range(n):
                    e={}
                    for s,b in dp[-1].items():
                        for x in range(1,min(n-1,2*h-s)+1):
                            z=b+g[x]
                            if e.get(s+x) is None or z>e[s+x]: e[s+x]=z
                    dp.append(e)
            if 2*h in dp[k]:
                if dp[k][2*h]>room: ok=False
                if dp[k][2*h]==room: tight.append((h,k))
    return ok,pairs,exc,tight
def check(D,ns=None):
    a=part1(D); b=True
    for n in ns or (range(D['n0'],D['n1']+1) if 'n0' in D else [D['n']]):
        t=time.time(); ok,pairs,exc,tight=part2(D,n,n<=9); b&=ok
        print('  part 2: n',n,'pairs',pairs,'exceptional',len(exc),exc,'equality at',tight if n<=9 else '-','OK' if ok else 'FAILS',round(time.time()-t,1),'s',flush=True)
    return a,b
if __name__=='__main__':
    good=len(sys.argv)>1
    for f in sys.argv[1:]:
        print(f.split('/')[-1],flush=True); r=check(json.load(open(f))); good&=all(r); print('  =>',r,flush=True)
    sys.exit(0 if good else 1)
