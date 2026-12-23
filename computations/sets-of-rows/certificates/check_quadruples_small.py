"""Exact check of the certificates for (C_4) with 6 <= n <= 27 (Theorem 8.3). Standard library only.
Usage: python3 check_quadruples_small.py quadruples_6.json quadruples_7.json quadruples_8.json quadruples_9.json quadruples_10_27.json
A file is for one n, or for all n from n0 to n1; then it is checked at every n of the range. P_r = sum_i C(h_i, r), P_0 = 1.
1. The identity: E phi - n(n-1)(n-2)(n-3)/16 = sum of coeff*term. Every term is expanded into products of conflict
   indicators, and the coefficients of all patterns are compared. All coeff are positive.
2. phi <= (u)_4 for all integers 0 <= h_i <= n-1 with sum 2h. For fixed h, phi = p + sum_i g(h_i) with g(0) = 0. If k rows
   have h_i >= 1, then sum_i g(h_i) <= 2h*lam + k*max_x(g(x) - lam*x) for every number lam. The program tries slopes of
   chords of g. If none is enough, it computes the exact maximum by dynamic programming, and prints how often."""
import json,sys,time
if not __debug__: sys.exit('do not run this program with -O: its checks are assertions')
from fractions import Fraction as F
from math import comb,factorial
from collections import defaultdict
from functools import lru_cache
@lru_cache(None)
def canon(edges):
    cand={(edges,(),())}; out=[]
    for _ in range(len(edges)):
        best=None; new=set()
        for rem,ps,rs in cand:
            for e in rem:
                for a,b in (e,e[::-1]):
                    P=ps;R=rs;tok=[]
                    for p,r in (a,b):
                        if p not in P: P=P+(p,)
                        if r not in R: R=R+(r,)
                        tok+=[P.index(p),R.index(r)]
                    tok=tuple(tok)
                    if best is None or tok<best: best=tok; new=set()
                    if tok==best: new.add((tuple(x for x in rem if x!=e),P,R))
        out.append(best); cand=new
    return tuple(out)
norm=lambda ed:tuple(sorted({(min(a,b),max(a,b)) for a,b in ed}))
rowsof=lambda ed:len({p[1] for e in ed for p in e})
def falling(n,a,b):                    # places for rows a..b-1 when a rows are used
    z=1
    for m in range(a,b): z*=n-m
    return z
@lru_cache(None)
def stats(r,j):
    """sum over ordered distinct leaves of a star with r leaves (r = 0: nothing) and j ordered pairs of rows, as shapes with multiplicities"""
    res=defaultdict(int); st=tuple((0,i) for i in range(1,r+1))
    def go(ed,R,k):
        if k==0: res[canon(norm(tuple(((a,a),(b,b)) for a,b in ed)))]+=1; return
        for a in range(R+1):
            R1=max(R,a+1)
            for b in range(R1+1):
                if b!=a: go(ed+((a,b),),max(R1,b+1),k-1)
    go(st,r+1 if r else 0,j); return dict(res)
def shaperows(s): return max([max(t[1],t[3]) for t in s],default=-1)+1
def special(D,n):
    """family file (coefficients = lists in powers of k = n-n0) at one n"""
    k=n-D['n0']; val=lambda c:sum(int(x)*k**e for e,x in enumerate(c))
    assert all(int(x)>=0 for t in D['terms'] for x in t['coeff'])
    return dict(n=n,denominator=D['denominator'],phi=[dict(r=p['r'],j=p['j'],coeff=val(p['coeff'])) for p in D['phi']],terms=[dict(rows=t['rows'],factors=t['factors'],coeff=val(t['coeff'])) for t in D['terms'] if val(t['coeff'])])
def check(f):
    D=json.load(open(f)); return all([check1(f,special(D,n)) for n in range(D['n0'],D['n1']+1)]) if 'n0' in D else check1(f,D)
def check1(f,D):
    t0=time.time(); n=D['n']; d=int(D['denominator']); acc=defaultdict(int); cnt=0; mr=0
    for t in D['terms']:
        r=t['rows']; R0=max(r)+1; c=int(t['coeff']); assert c>0 and set(r)==set(range(R0)) and R0<=n
        ex=[((),tuple(r),R0,16*c)]
        assert sum(x[0]=='s' for x in t['factors'])<=4
        for x in t['factors']:
            nx=[]
            for ed,rw,R,q in ex:
                if x[0]=='s':
                    a=x[1]; assert q%2==0; nx.append((ed,rw,R,q//2)); y=len(rw)
                    for j in range(R+1):
                        if j!=rw[a]: nx.append((ed+(((a,rw[a]),(y,j)),),rw+(j,),max(R,j+1),-q))
                else:
                    a,b=x[1:]; assert x[0] in 'cd' and rw[a]!=rw[b]; e=((a,rw[a]),(b,rw[b]))
                    if x[0]=='c': nx.append((ed+(e,),rw,R,q))
                    else: nx+=[(ed,rw,R,q),(ed+(e,),rw,R,-q)]
            ex=nx
        for ed,rw,R,q in ex:
            cnt+=1; ed=norm(ed); l=rowsof(ed); mr=max(mr,R)
            if R<=n: acc[canon(ed)]+=q*falling(n,l,R)
    lhs=defaultdict(F); A={}
    for p in D['phi']:
        r,j,c=p['r'],p['j'],int(p['coeff']); A[r,j]=c
        for s,m in stats(r,j).items():
            if shaperows(s)<=n: lhs[s]+=F(16*c*m,2**j*(factorial(r) if r else 1))
    lhs[()]-=d*n*(n-1)*(n-2)*(n-3)
    keys=set(acc)|set(lhs); bad=sum(lhs[s]!=acc[s] for s in keys); 
    dp=pairs=0; worst=None
    for h in range(n*(n-1)//2+1):
        p=sum(c*h**j for (r,j),c in A.items() if r==0); g=[0]+[sum(c*comb(x,r)*h**j for (r,j),c in A.items() if r) for x in range(1,n)]; table=None
        for k in range(0,n+1):
            if not (k<=2*h<=k*(n-1)): continue
            pairs+=1; u=n-k; need=d*u*(u-1)*(u-2)*(u-3)-p        # want: max sum g <= need
            if k==0: assert need>=0; continue
            lo,hi=2*h//k,-(-2*h//k); ok=False
            # slope candidates: chords over the mean 2h/k
            for a in range(1,lo+1):
                for b in range(max(hi,a+1),n):
                    lam=F(g[b]-g[a],b-a); mu=max(g[x]-lam*x for x in range(1,n))
                    if 2*h*lam+k*mu<=need: ok=True; break
                if ok: break
            if not ok:
                dp+=1
                if table is None:
                    table=[{0:0}]
                    for _ in range(n):
                        q={}
                        for s,v in table[-1].items():
                            for x in range(1,n):
                                if s+x<=2*h and (s+x not in q or q[s+x]<v+g[x]): q[s+x]=v+g[x]
                        table.append(q)
                if table[k].get(2*h) is not None and table[k][2*h]>need: print('PHI FAILS n',n,'h',h,'k',k); return False
    print(f.split('/')[-1],'n',n,'terms',len(D['terms']),'products',cnt,'shapes',len(keys),'rows per term <=',mr,'different',bad,'| phi: pairs (h,k)',pairs,'by dynamic programme',dp,'| bits',d.bit_length(),'OK' if bad==0 else 'WRONG',round(time.time()-t0,1),'s',flush=True)
    return bad==0
if __name__=='__main__':
    sys.exit(0 if all([check(f) for f in sys.argv[1:]]) else 1)
