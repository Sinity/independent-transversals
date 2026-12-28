"""Controls for verify.py.  Damaged certificates must be rejected, and the costs of random cases are computed once more in the direct way, on words of labels
with all weights and without letters for pairs of hosts.  Standard library only, about a minute.   python3 -I controls.py"""
import collections,copy,importlib.util,itertools,os,random
from fractions import Fraction as Q
_s=importlib.util.spec_from_file_location('v',os.path.join(os.path.dirname(os.path.abspath(__file__)),'verify.py'));v=importlib.util.module_from_spec(_s);_s.loader.exec_module(v)
W,C=v.load();rng=random.Random(1)
def rejected(f,*a):
    try: f(*a)
    except AssertionError: return True
    return False
def shifted(D,laws):
    """moves probability 1/D from one word to another in one law"""
    laws=copy.deepcopy(laws);l=rng.choice(laws);i=rng.choice([i for i,x in enumerate(l) if x]);j=rng.choice([j for j in range(len(l)) if j!=i]);l[i]-=1;l[j]+=1;return laws
small=[w for w in W if len(w[0])<=4];res={}
def count(name,x): a=res.setdefault(name,[0,0]);a[0]+=x;a[1]+=1
for n in rng.sample(range(len(small)),150):
    L,M,cases=small[n];k=rng.randrange(len(cases));e,D,laws=cases[k]
    count('window, one unit moved',rejected(v.check_window,L,M,cases[:k]+[(e,D,shifted(D,laws))]+cases[k+1:]))
    count('window, one case missing',rejected(v.check_window,L,M,cases[:k]+cases[k+1:]))
    if M: count('window, one new conflict missing',rejected(v.check_window,L,M[1:],cases))
    if len(laws)>1 and laws[0]!=laws[1]: count('window, two laws exchanged',rejected(v.check_window,L,M,cases[:k]+[(e,D,[laws[1],laws[0]]+laws[2:])]+cases[k+1:]))
for n in rng.sample(range(len(C)),150):
    L,s,D,laws=C[n];count('cycle, one unit moved',rejected(v.check_cycle,L,s,D,shifted(D,laws)))
# uniform rows and the bound 1/2 alone are not enough: a legal law of a link with uniform rows that breaks (R1), the additive coupling of additive.py
L=[frozenset({(2,0),(3,0),(3,1)}),frozenset()];R=v.Run(L);f=[[18,10,4,4],[18,10,4,4],[0,16,10,10],[0,0,18,18]]
count('link, additive coupling',rejected(v.check_cycle,L,(0,1,2,3),36,[[sum(r[z] for z in l) for l in R.let[0]] for r in f]))
# the enumeration needs the list
import contextlib,io
def enum(W,C):
    with contextlib.redirect_stdout(io.StringIO()): v.enumerate_all(W,C)
one=[w for w in W if len(w[0])==2]
count('enumeration without a window of one row',rejected(enum,[w for w in W if w is not one[0]],C))
for k in (1,2,3,4,5): count(f'enumeration without the windows of {k} rows',rejected(enum,[w for w in W if len(w[0])!=k+1],C))
count('enumeration without fifty cycles',rejected(enum,W,[c for c in C if len(c[0])==2]+[c for c in C if len(c[0])>2][50:]))
count('enumeration without one link',rejected(enum,W,[c for i,c in enumerate(C) if c is not next(x for x in C if len(x[0])==2)]))
for k,(a,b) in res.items(): print(f'{k}: {a} of {b} rejected')
def direct(L,N,D):
    """largest weighted cost over all nonempty sets of rows"""
    R=v.Run(L);k=R.k;P=collections.Counter();Ws=[]
    for w,x in zip(R.words,N):
        c=[R.let[i][w[i]] for i in range(k)];m=1
        for l in c: m*=len(l)
        for y in itertools.product(*c): P[y]+=Q(x,D*m)
    for i in range(1,k+1): h=[z for z in range(4) if v.degree(L,i,z)==0];Ws.append([[Q(1)]*4]+[[Q(4,3) if z in A else Q(2,3) for z in range(4)] for r in (1,2) for A in itertools.combinations(h,r)])
    best=Q(0)
    for r in range(1,k+1):
        for T in itertools.combinations(range(k),r):
            M=collections.Counter()
            for y,p in P.items(): M[tuple(y[i] for i in T)]+=p
            for ws in itertools.product(*[Ws[i] for i in T]):
                s=Q(0)
                for y,p in M.items():
                    x=p*p
                    for a,w in zip(y,ws): x*=w[a]
                    s+=x
                best=max(best,2**r*s)
    return best
top=[Q(0),Q(0)]
for L,M,cases in rng.sample(W,1000):
    e,D,laws=rng.choice(cases);kinds=sorted(set(e));mean=[sum(e.count(k)*l[j] for k,l in zip(kinds,laws)) for j in range(len(laws[0]))]
    a=max(direct(L,l,D) for l in laws);b=direct(L,mean,4*D);assert a<=1 and 2*b<=1;top=[max(top[0],a),max(top[1],b)]
print('1000 cases computed directly: largest cost given the ends',top[0],'and largest average cost',top[1])
