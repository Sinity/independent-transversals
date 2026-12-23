"""Partial search with a SAT solver for Question 9.4, for fixed row sizes and fixed integer costs (least cost 0 in every row): is there
a graph that satisfies the hypothesis and in which every independent transversal costs more than the sum of the averages of the rows?
A solution would be a counterexample. Costs run over the integer vectors with values 0..D up to symmetry; dominated ones are skipped.
Mode K: at most min(k,|V_i|-k) conflicts at each label. Mode U: condition (6.1); k is ignored.
Needs the SAT solver CaDiCaL: the program `cadical` on the PATH, or its path in the variable CADICAL.
Usage: python3 question_9_4_sat.py MODE k D SECONDS SIZES[/SIZES...], e.g. K 2 3 100 4,4,3/4,3,3"""
import itertools,subprocess,sys,os
from fractions import Fraction as F
CAD=os.environ.get('CADICAL','cadical')
class CNF:
    def __init__(s): s.n=0; s.c=[]
    def v(s): s.n+=1; return s.n
    def atmost(s,lits,m,cond=None):   # cond -> sum(lits)<=m ; Sinz counter
        pre=[] if cond is None else [-cond]
        if m<0: s.c.append(pre); return
        if len(lits)<=m: return
        if m==0:
            for l in lits: s.c.append(pre+[-l])
            return
        prev=None
        for i,l in enumerate(lits):
            cur=[s.v() for _ in range(m)] if i<len(lits)-1 else None
            if cur:
                s.c.append(pre+[-l,cur[0]])
                if prev:
                    for j in range(m):
                        s.c.append(pre+[-prev[j],cur[j]])
                        if j: s.c.append(pre+[-l,-prev[j-1],cur[j]])
            if prev: s.c.append(pre+[-l,-prev[m-1]])
            prev=cur
def build(sz,z,mode,k=None,cap=None):
    row=[i for i,s in enumerate(sz) for _ in range(s)]; off=[sum(sz[:i]) for i in range(len(sz))]
    N=len(row); C=CNF(); e={}
    for a in range(N):
        for b in range(a+1,N):
            if row[a]!=row[b]: e[a,b]=e[b,a]=C.v()
    ne=C.n
    avg=sum(F(sum(zz),len(zz)) for zz in z); lim=avg.numerator//avg.denominator   # cost<=lim must be blocked
    rows=[[(off[i]+j,z[i][j]) for j in range(s)] for i,s in enumerate(sz)]
    def rec(i,c,t):
        if i==len(rows):
            C.c.append([e[a,b] for a,b in itertools.combinations(t,2)]); return
        for v,cv in rows[i]:
            if c+cv<=lim: rec(i+1,c+cv,t+[v])
    rec(0,0,[])
    if mode=='K':
        for a in range(N):
            C.atmost([e[a,b] for b in range(N) if row[b]!=row[a]],min(k,sz[row[a]]-k))
    else:
        for a in range(N):
            for b in range(a+1,N):
                if row[a]==row[b]: continue
                m=min(sz[row[a]],sz[row[b]]) if cap is None else cap(sz[row[a]],sz[row[b]])
                L=[]
                for v in range(N):
                    if row[v]==row[a]: L.append(e[b,v])
                    elif row[v]==row[b]: L.append(e[a,v])
                    else:
                        o=C.v(); C.c.append([-e[a,v],o]); C.c.append([-e[b,v],o]); L.append(o)
                C.atmost(L,m,cond=e[a,b])
    return C,e,ne,avg,lim
def solve(sz,z,mode,k=None,cap=None,tl=20):
    C,e,ne,avg,lim=build(sz,z,mode,k,cap)
    s='p cnf %d %d\n'%(C.n,len(C.c))+'\n'.join(' '.join(map(str,c))+' 0' for c in C.c)+'\n'
    p=subprocess.run([CAD,'-q','-t',str(tl)],input=s,capture_output=True,text=True)
    if p.returncode==20: return False
    if p.returncode==10:
        m=set(int(x) for l in p.stdout.splitlines() if l.startswith('v') for x in l[1:].split())
        return [(a,b) for (a,b),v in e.items() if a<b and v in m]
    return None
import time,random
from collections import Counter
mode,k,D,secs=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
t0=time.time()
for spec in sys.argv[5].split('/'):
    sz=tuple(map(int,spec.split(','))); ts=time.time()
    groups=[(s,len(list(g))) for s,g in itertools.groupby(sz)]
    opts=[]
    for s,m in groups:
        rows=[(0,)+c for c in itertools.combinations_with_replacement(range(D+1),s-1)]
        opts.append(list(itertools.combinations_with_replacement(rows,m)))
    Z=[]
    for ch in itertools.product(*opts):
        z=[r for g in ch for r in g]; A=sum(F(sum(r),len(r)) for r in z); lim=A.numerator//A.denominator; gap=lim+1-A
        if lim<1 or any(gap>F(1,len(r)) and min(r[1:])<D for r in z): continue
        Z.append(z)
    random.seed(0); random.shuffle(Z); C=Counter()
    for z in Z:
        if time.time()-t0>secs: break
        r=solve(sz,z,mode,k,tl=20); C['no graph' if r is False else 'undecided' if r is None else 'FOUND']+=1
        if r: print('COUNTEREXAMPLE',mode,k,sz,z,r,flush=True); break
    print(mode,k if mode=='K' else '',sz,'costs<=%d'%D,'to test',len(Z),dict(C),'%.0fs'%(time.time()-ts),flush=True)
