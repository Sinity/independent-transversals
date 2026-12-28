"""An exact test of the local lemma (Lemma 2.4) and of the reduction from blocks to rows (Theorem 2.2) on small random examples.
Standard library, fractions.   python3 -I lemma.py [seed seconds]
Lemma 2: random rows with lists of L labels, X_r = a label with probability eps/L or none, conflict events C_ab and one event "many rows have a label" that
involves all rows and is entered through the expansion of Lemma 2.5.  Whenever hypothesis (5) holds, all conclusions of parts 1 and 2 are compared with the
exact conditional law.
Reduction: a random law on words of two rows with uniform rows is turned into a row with N labels, and degrees are compared with the bound in the text."""
import itertools,random,sys,time
from fractions import Fraction as Q
seed,T=(sys.argv[1:]+['1','20'][len(sys.argv)-1:])[:2];rng=random.Random(int(seed));T=float(T);t0=time.time();tests=used=skipped=0;tight=Q(0)
def powers(k): return itertools.product((0,1),repeat=k)
while time.time()-t0<T:
    n=rng.choice([3,4]);L=rng.choice([2,3]);eps=Q(1,rng.choice([4,6,10,20]));p=eps/L;V=[(r,a) for r in range(n) for a in range(L)]
    E=[(u,v) for u,v in itertools.combinations(V,2) if u[0]!=v[0] and rng.random()<rng.choice([.1,.3])]
    y=Q(rng.choice([1,2,3]),1);m=rng.choice([n-1,n]);tests+=1                                    # rare event B: at least m rows have a label.  1_B <= (1+y)^(#-m)
    xc=Q(rng.choice([15,20,30]),10)*p*p;xb=Q(1,rng.choice([4,10,40]))
    if xc>Q(1,2): skipped+=1;continue
    q=[1/(1-xb) for _ in range(n)]
    for u,v in E:
        for r in (u[0],v[0]): q[r]/=1-xc
    hyp=all(q[u[0]]*q[v[0]]*p*p<=xc for u,v in E)
    s=Q(1)
    for r in range(n): s*=1+q[r]*eps*y
    if not(hyp and s/(1+y)**m<=xb): skipped+=1;continue
    used+=1;law={}
    for w in itertools.product([None]+list(range(L)),repeat=n):
        k=sum(a is not None for a in w);pr=p**k*(1-eps)**(n-k)
        if k>=m or any(w[u[0]]==u[1] and w[v[0]]==v[1] for u,v in E): continue
        law[w]=pr
    Z=sum(law.values());assert Z>0
    for k in (1,2):
        for S in itertools.combinations(range(n),k):
            for vals in itertools.product([None]+list(range(L)),repeat=k):
                pf=Q(1);qs=Q(1)
                for r,a in zip(S,vals): pf*=(1-eps if a is None else p);qs*=q[r]
                pc=sum(x for w,x in law.items() if all(w[r]==a for r,a in zip(S,vals)))/Z
                assert pc<=qs*pf;tight=max(tight,pc/(qs*pf))                                     # part 1
                beta=Q(0)                                                                        # part 2
                fix=dict(zip(S,vals))
                for u,v in E:
                    if u[0] in fix or v[0] in fix:
                        b=Q(1)
                        for z in (u,v): b*=(Q(fix[z[0]]==z[1]) if z[0] in fix else q[z[0]]*p)
                        beta+=b
                b=1/(1+y)**m
                for r in range(n): b*=(1+y if fix[r] is not None else 1) if r in fix else 1+q[r]*eps*y
                beta+=b;assert pc>=pf*(1-beta)
print(f'Lemma 2: {used} examples satisfied the hypothesis, {skipped} did not; no violation, largest quotient in part 1: {float(tight):.4f}')
t0=time.time();cnt=0
while time.time()-t0<T:
    d=rng.choice([2,3,4]);m=2*d;N=0;W={}                                                         # two blocks of two rows, laws = averages of permutations of labels
    k=rng.choice([1,2,3]);laws=[]
    for B in range(2):
        nu={}
        for _ in range(k):
            s=rng.sample(range(m),m)
            for a in range(m): nu[a,s[a]]=nu.get((a,s[a]),0)+1
        laws.append(nu)
    N=k*m;out={(r,a):set() for r in range(4) for a in range(m)}                                   # rows 0,1 form block 0, rows 2,3 block 1
    for _ in range(rng.randrange(1,4*d)):
        u=(rng.randrange(2),rng.randrange(m));v=(2+rng.randrange(2),rng.randrange(m));out[u].add(v);out[v].add(u)
    for B in range(2):
        for w in laws[B]:
            hit=set().union(*(out[2*B+i,w[i]] for i in range(2)));deg=sum(c for z,c in laws[1-B].items() if any((2*(1-B)+i,z[i]) in hit for i in range(2)))
            assert deg<=len(hit)*Q(N,2*d);cnt+=1
print(f'reduction: {cnt} words, the number of conflicts in the reduced system never exceeds N/(2d) times the number of outside labels')
