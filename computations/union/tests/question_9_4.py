"""Search for a counterexample to Question 9.4: random graphs on rows of different sizes with no independent transversal law
that is uniform in every row. Mode U: condition (6.1). Mode K: at most min(k,|V_i|-k) conflicts at each label, as in Corollary 6.4.
A linear program decides each graph. Usage: python3 question_9_4.py   (NumPy and SciPy, 90 seconds)"""
import random,itertools,sys,time
import numpy as np
from scipy.optimize import linprog
random.seed(1)
def feasible(sz,E):
    off=[sum(sz[:i]) for i in range(len(sz))]; rows=[[off[i]+a for a in range(s)] for i,s in enumerate(sz)]
    T=[t for t in itertools.product(*rows) if not any((a,b) in E for a,b in itertools.combinations(t,2))]
    if not T: return None
    n=sum(sz); A=np.zeros((n,len(T)))
    for j,t in enumerate(T):
        for v in t: A[v,j]=1
    b=np.array([1/s for s in sz for _ in range(s)])
    r=linprog(np.zeros(len(T)),A_eq=A,b_eq=b,method='highs'); return r.status==0
def gen(mode):
    n=random.randint(2,5); k=random.randint(1,3)
    sz=[random.randint(k+1 if mode=='K' else 1,5) for _ in range(n)]
    if np.prod(sz)>700: return None
    row=[i for i,s in enumerate(sz) for _ in range(s)]; N=len(row); nb=[set() for _ in range(N)]; E=set()
    ps=[(a,b) for a in range(N) for b in range(a+1,N) if row[a]!=row[b]]; random.shuffle(ps)
    ok=(lambda v:len(nb[v])<=min(k,sz[row[v]]-k)) if mode=='K' else None
    for a,b in ps:
        nb[a].add(b);nb[b].add(a)
        if mode=='K': good=ok(a) and ok(b)
        else: good=all(len(nb[x]|nb[y])<=min(sz[row[x]],sz[row[y]]) for z in(a,b) for y in nb[z] for x in(z,))
        if good:E.add((a,b))
        else: nb[a].discard(b);nb[b].discard(a)
    return k,sz,E
for mode in('K','U'):
    t0=time.time();c=0;bad=[]
    while time.time()-t0<45:
        g=gen(mode)
        if not g: continue
        k,sz,E=g
        if len(set(sz))==1: continue
        c+=1; f=feasible(sz,E)
        if not f: bad.append((sum(sz),k,sz,sorted(E),f))
    print(mode,'graphs with unequal rows',c,'failures',len(bad),'smallest',min(bad,key=lambda x:(x[0],len(x[3]))) if bad else None,'no IT at all:',sum(1 for b in bad if b[4] is None),flush=True)
