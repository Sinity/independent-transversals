"""Exact check of Proposition 6.6 of the paper.  Standard library only, integers and fractions.

    python3 -I verify.py              everything, about ten seconds
    python3 -I verify.py PART PARTS   the laws number PART, PART+PARTS, ... and the enumeration in part 0

Rows have labels 0..3.  A run with k rows is a list of links H_0,...,H_k.  H_i is the set of conflicts (label of row i, label of row i+1).  Rows 1..k are
the rows of the run, rows 0 and k+1 its ends.  A host is a label of an inner row without conflicts.  If a row has exactly two hosts they are treated as one
letter, which stands for the two labels with equal probability."""
import gzip,itertools,json,os,sys
from fractions import Fraction as Q
HERE=os.path.dirname(os.path.abspath(__file__));PERM=list(itertools.permutations(range(4)));PAIRS=list(itertools.combinations(range(4),2))
SUBSETS=[()]+[(z,) for z in range(4)]+PAIRS

# ---- runs -------------------------------------------------------------------------------------------------------------------------------------------
def degree(L,i,z): return sum(y==z for _,y in L[i-1])+sum(x==z for x,_ in L[i])
def degrees(L,i): return [degree(L,i,z) for z in range(4)]
def reverse(L): return [frozenset((y,x) for x,y in H) for H in reversed(L)]
def form(adj,name):
    """Isomorphism class of a conflict graph whose vertices are labels named by their rows.  All degrees are at most two, so it is a union of paths and
    cycles, and the words of row names along them determine it."""
    out=[];done=set()
    for start in sorted(adj,key=lambda v:len(adj[v])):                                  # ends of paths come before the vertices of cycles
        if start in done: continue
        w=[start];done.add(start)
        while True:
            nxt=[v for v in adj[w[-1]] if v not in done]
            if not nxt: break
            w.append(nxt[0]);done.add(nxt[0])
        w=[name(v) for v in w]
        if len(adj[start])<2: out.append((0,min(tuple(w),tuple(w[::-1]))))
        else: out.append((1,min(tuple(v[i:]+v[:i]) for v in (w,w[::-1]) for i in range(len(w)))))
    return tuple(sorted(out))
def run_form(L):
    adj={(i,z):[] for i in range(1,len(L)) for z in range(4)}
    for i,H in enumerate(L):
        for x,y in H: adj.setdefault((i,x),[]).append((i+1,y));adj.setdefault((i+1,y),[]).append((i,x))
    return form(adj,lambda v:v[0])
def cycle_form(L,s):
    """label a of row 0 is identified with label s[a] of the last row.  The root row gets the name 0"""
    k=len(L)-1;adj={(i,z):[] for i in range(k+1) for z in range(4)}
    for i,H in enumerate(L):
        for x,y in H:
            u=(i,x);v=(i+1,y) if i<k else (0,s.index(y));adj[u].append(v);adj[v].append(u)
    return min(form(adj,lambda v:v[0]),form(adj,lambda v:(k+1-v[0])%(k+1)))
def joined(m): return frozenset((a,z) for a,S in enumerate(m) for z in S)                    # m[a] = labels in conflict with label a of the end row
def turned(m): return frozenset((z,a) for a,z in joined(m))
def ends_of(L): return [tuple(sorted(y for x,y in L[0] if x==a)) for a in range(4)],[tuple(sorted(x for x,y in L[-1] if y==c)) for c in range(4)]

# ---- costs ------------------------------------------------------------------------------------------------------------------------------------------
def letters(deg):
    h=tuple(z for z in range(4) if deg[z]==0);return [h]+[(z,) for z in range(4) if deg[z]] if len(h)==2 else [(z,) for z in range(4)]
def factors(deg):
    """for each weight of the row the numbers 3*2*(sum of W over the letter)/(size of the letter)^2: the cost of a letter with probability p is a third of
    this times p^2.  Weights: 1, and W_A = 4/3 on A, 2/3 elsewhere, for the largest sets A of at most two hosts (smaller sets give smaller weights)"""
    h=[z for z in range(4) if deg[z]==0];W=[[Q(1)]*4]+[[Q(4,3) if z in A else Q(2,3) for z in range(4)] for A in itertools.combinations(h,min(2,len(h))) if h]
    out=[[6*sum(w[z] for z in l)/len(l)**2 for l in letters(deg)] for w in W];assert all(f.denominator==1 for r in out for f in r);return [[int(f) for f in r] for r in out]
class Run:
    def __init__(s,L):
        s.L=L;s.k=len(L)-1;deg=[degrees(L,i) for i in range(1,s.k+1)];assert all(max(d)<=2 for d in deg)
        s.let=[letters(d) for d in deg];s.fac=[factors(d) for d in deg]
        s.words=[w for w in itertools.product(*[range(len(l)) for l in s.let])
                 if not any((x,y) in L[i+1] for i in range(s.k-1) for x in s.let[i][w[i]] for y in s.let[i+1][w[i+1]])]
    def avoids(s,w,first,last): return not any(z in first for z in s.let[0][w[0]]) and not any(z in last for z in s.let[-1][w[-1]])
    def uniform(s,total,mass):
        """does the integer vector with sum `mass` give every label a quarter of it"""
        for i in range(s.k):
            t=[0]*len(s.let[i])
            for w,n in zip(s.words,total): t[w[i]]+=n
            if any(4*x!=mass*len(l) for x,l in zip(t,s.let[i])): return False
        return True
    def gram(s,vec):
        """for every nonempty set T of rows and every choice of weights: (size of T, matrix of 3^|T| times the scalar products of the marginals on T)"""
        n=len(vec)
        for r in range(1,s.k+1):
            for T in itertools.combinations(range(s.k),r):
                marg={}
                for j,w in enumerate(s.words):
                    key=tuple(w[i] for i in T);v=marg.get(key)
                    if v is None: marg[key]=[x[j] for x in vec]
                    else:
                        for a in range(n): v[a]+=vec[a][j]
                sq={key:[v[a]*v[b] for a in range(n) for b in range(a+1)] for key,v in marg.items()}
                def reduce(sq,i):                                                         # sum over the letters of the rows T[i:], one row after the other
                    if i<0: yield sq[()];return
                    for f in s.fac[T[i]]:
                        t={}
                        for key,v in sq.items():
                            c=f[key[-1]];u=t.get(key[:-1])
                            if u is None: t[key[:-1]]=[c*x for x in v]
                            else:
                                for j,x in enumerate(v): u[j]+=c*x
                        yield from reduce(t,i-1)
                for g in reduce(sq,r-1): yield r,g
def tri(a,b): return a*(a+1)//2+b if a>=b else b*(b+1)//2+a

# ---- windows ----------------------------------------------------------------------------------------------------------------------------------------
def check_window(L,M,cases):
    """removable windows: legality, uniform mean and (20)"""
    R=Run(L);m,q=ends_of(L);M=set(M)
    for z in range(4): assert sum(a==z for a,_ in M)<=len(m[z]) and sum(c==z for _,c in M)<=len(q[z])
    assert not any({(a,c),(a,d),(b,c),(b,d)}<=M for a,b in PAIRS for c,d in PAIRS)
    have=set()
    for ends,D,laws in cases:
        kinds=sorted(set(ends));mult=[ends.count(e) for e in kinds];assert len(ends)==4 and len(laws)==len(kinds)
        for (f,g),N in zip(kinds,laws):
            assert len(N)==len(R.words) and sum(N)==D and min(N)>=0 and all(not n or R.avoids(w,f,g) for w,n in zip(R.words,N))
        mean=[sum(c*N[j] for c,N in zip(mult,laws)) for j in range(len(R.words))];assert R.uniform(mean,4*D)
        for r,g in R.gram(list(laws)+[mean]):
            n=len(laws);assert all(g[tri(a,a)]<=3**r*D*D for a in range(n))               # cost at most 1 given the ends
            assert 2*g[tri(n,n)]<=3**r*16*D*D                                             # cost at most 1/2 on average
        have.add(tuple(sorted(ends)))
    for s in PERM:
        if not any(s[a]==c for a,c in M): assert tuple(sorted((m[a],q[s[a]]) for a in range(4))) in have

# ---- cycles hanging at a root row, and links --------------------------------------------------------------------------------------------------------
def member(W,A):
    """Lemma 6.5: is W at most a mixture of 1 and the weights W_B with B in A, |B| <= 2"""
    s=min([Q(1)]+[3*(1-W[x]) for x in range(4) if x not in A]);e=[3*(W[a]-1) for a in A]
    return s>=0 and all(x<=s for x in e) and sum(max(Q(0),(x+s)/2) for x in e)<=2*s
def check_cycle(L,s,D,laws):
    """conditions R1-R3 for the law that is laws[a]/D given the label a of the root row"""
    R=Run(L);m,q=ends_of(L);A=[a for a in range(4) if len(m[a])+len(q[s[a]])==2];assert all(len(m[a])+len(q[s[a]])<=2 for a in range(4)) and len(laws)==4
    for a,N in enumerate(laws):
        assert len(N)==len(R.words) and sum(N)==D and min(N)>=0 and all(not n or R.avoids(w,m[a],q[s[a]]) for w,n in zip(R.words,N))
    assert R.uniform([sum(x) for x in zip(*laws)],4*D)
    for r,g in R.gram(laws):
        U=3**r*D*D;K=[[g[tri(a,b)] for b in range(4)] for a in range(4)]
        assert sum(map(sum,K))<=8*U                                                       # cost at most 1/2
        if all(K[a][a]<=U for a in range(4)): continue
        K=[[Q(x,U) for x in row] for row in K];assert member([K[a][a] for a in range(4)],A)
        assert any(member([sum(max(Q(0),x-1+t) for x in row)/(2*t) for row in K],A) for t in (Q(1,5),Q(1,4),Q(1)))

# ---- enumeration ------------------------------------------------------------------------------------------------------------------------------------
NEW=[m for m in itertools.combinations_with_replacement(SUBSETS,4) if any(m) and all(sum(z in S for S in m)<=2 for z in range(4))]
FREE=[m for m in NEW if not any(len(S)==2 and m.count(S)>1 for S in m)]                     # links without K22
def saturated(L,i):
    """no conflict can be added between a label of row i and one of row i+1 that have one conflict each, unless this makes a K22"""
    H=L[i]
    for x in range(4):
        for y in range(4):
            if (x,y) in H or degree(L,i,x)!=1 or degree(L,i+1,y)!=1: continue
            if not any({(x,b),(a,y),(a,b)}<=H for a in range(4) for b in range(4)): return False
    return True
def closings(L):
    """the ways to identify the two ends of a run, leaving out those where a conflict can be added at a label of the root row that has none"""
    m,q=ends_of(L);one=1 in degrees(L,1) or 1 in degrees(L,len(L)-1)
    for s in PERM:
        u=[len(m[a])+len(q[s[a]]) for a in range(4)]
        if max(u)<=2 and not (one and 0 in u): yield s
def enumerate_all(windows,cycles):
    listed=set()
    for L,_,_ in windows: listed|={run_form(L),run_form(reverse(L))}
    ok={(len(L)-1,cycle_form(L,s)) for L,s,_,_ in cycles if len(L)>2};links={run_form(L) for L,_,_,_ in cycles if len(L)==2};used=set()
    for m in [((),)*4]+NEW: assert run_form([joined(m),frozenset()]) in links
    key=lambda L:min(run_form(L),run_form(reverse(L)));T={}
    for m in FREE:
        for q in FREE:
            if all(sum(z in S for S in m+q)<=2 for z in range(4)):
                L=[joined(m),turned(q)];f=run_form(L)
                if f not in listed: T[key(L)]=L
    print(f'runs without a listed window: 1 row {len(T)}',end='')
    n=1
    while T:
        n+=1;R={}
        for A in T.values():
            for B in (A,reverse(A)):
                for m in FREE:
                    L=B+[turned(m)]
                    if max(degrees(L,n))>2 or not saturated(L,n-1): continue
                    if any(run_form(L[j:]) in listed for j in range(1,n)): continue
                    R[key(L)]=L
        need={cycle_form(L,s) for L in R.values() for s in closings(L)};assert all((n,f) in ok for f in need),'missing cycle';used|={(n,f) for f in need}
        T={k:L for k,L in R.items() if run_form(L) not in listed};print(f', {n} rows {len(T)} (cycles to check {len(need)})',end='',flush=True)
        assert n<20
    print(f'\nlinks {len(links)}, cycles used {len(used)} of {len(ok)}')

def load():
    d=json.load(gzip.open(os.path.join(HERE,'cactus.json.gz')));H=lambda t:frozenset((int(t[i]),int(t[i+1])) for i in range(0,len(t),2));S=lambda t:tuple(map(int,t))
    return [([H(t) for t in L],sorted(H(M)),[(tuple((S(f),S(g)) for f,g in e),D,laws) for e,D,laws in cases]) for L,M,cases in d['windows']],[([H(t) for t in L],S(s),D,laws) for L,s,D,laws in d['cycles']]
if __name__=='__main__':
    part,parts=map(int,sys.argv[1:3]) if len(sys.argv)>2 else (0,1);windows,cycles=load();W=windows[part::parts];C=cycles[part::parts]
    for w in W: check_window(*w)
    print(f'part {part}: {len(W)} of {len(windows)} windows with {sum(len(w[2]) for w in W)} cases are correct',flush=True)
    for c in C: check_cycle(*c)
    print(f'part {part}: {len(C)} of {len(cycles)} links and hanging cycles are correct',flush=True)
    if part==0: enumerate_all(windows,cycles)
    print(f'part {part}: ALL CHECKS PASSED')
