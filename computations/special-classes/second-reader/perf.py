# own check of section 9: Prop 9.3 on random perfect K (max-entropy law by iterative scaling at p from a random law with full support or on faces),
# (9.2), theorem 9.1; and the affine-plane block (d=4 units) hypotheses
import random
from itertools import combinations,product,permutations
from math import log,factorial
random.seed(4242)
def perfect(V,adj):
    # Berge test: no odd hole, no odd antihole
    def oddhole(A):
        for s in V:
            st=[(s,)]
            while st:
                p=st.pop();l=p[-1]
                for w in A[l]:
                    if w<=s or w in p: continue
                    nb=[x for x in p if w in A[x]]
                    if nb==[l]: st.append(p+(w,))
                    elif len(p)>=4 and len(p)%2==0 and set(nb)=={l,s}: return True
        return False
    co={v:set(V)-adj[v]-{v} for v in V}
    return not oddhole(adj) and not oddhole(co)
def cliques(V,adj):
    out=[]
    def rec(c,cand):
        if c:out.append(c)
        for i,v in enumerate(cand):rec(c+(v,),[w for w in cand[i+1:] if w in adj[v]])
    rec((),V);return out
def lam_exact(p,row,C):
    # Lambda via (9.1): F-sum Delta, Delta by Moebius over cliques; E(A)=sum h + h(1-p(A))
    h=lambda t:-t*log(t) if t>1e-15 else 0.
    R={};
    for A in C:
        R[A]=h(max(0,1-sum(p[v] for v in A)))+sum(h(p[v]) for v in A)
    tot=0
    for A in C:
        for k in range(1,len(A)+1):
            for B in combinations(A,k):tot+=(-1)**(len(A)-k)*R[B]
    return sum(h(p[v]) for v in range(len(p)))-tot
def maxent(T,p,s,it=6000):
    y=[1.]*s;
    for _ in range(it):
        w=[1.]*len(T)
        for i,t in enumerate(T):
            for v in t:w[i]*=y[v]
        Z=sum(w);q=[0.]*s
        for i,t in enumerate(T):
            for v in t:q[v]+=w[i]/Z
        err=max(abs(a-b) for a,b in zip(p,q))
        if err<1e-11:break
        for v in range(s):
            if q[v]>0:y[v]*=(p[v]/q[v])**.5 if p[v]>0 else 0
        m=max(y);y=[a/m for a in y]
    return -sum(a/Z*log(a/Z) for a in w if a>0),err
cnt=0;mx=-9;pts=0;b=0;skip=0;mono=0
while cnt<250:
    n=random.choice((2,3,3,4));q=random.choice((2,3,4)) if n<4 else 2
    s=n*q;row=[v//q for v in range(s)];V=list(range(s));dens=random.random()
    adj={v:{w for w in V if w!=v and row[w]==row[v]} for v in V}
    for u,v in combinations(V,2):
        if row[u]!=row[v] and random.random()<dens:adj[u].add(v);adj[v].add(u)
    if not perfect(V,adj):continue
    T=[t for t in product(*[[r*q+a for a in range(q)] for r in range(n)]) if all(t[j] not in adj[t[i]] for i in range(n) for j in range(i))]
    if len(T)<2:continue
    cnt+=1;C=cliques(V,adj)
    for face in range(3):
        U=T if face==0 else random.sample(T,random.randint(2,min(len(T),4)))
        w=[random.expovariate(1)+.02 for _ in U];z=sum(w);p=[0.]*s
        for a,t in zip(w,U):
            for v in t:p[v]+=a/z
        H,err=maxent(T,p,s)
        if err>1e-7:skip+=1;continue
        F=-sum(x*log(x) for x in p if x>0);L=lam_exact(p,row,C);pts+=1;mx=max(mx,F-H-L)
print('9.3 perfect systems',cnt,'points',pts,'skipped',skip,'max D-Lambda',mx,flush=True)
# necessity: C5, one label per... rows of 2 (label + dummy)
# affine-plane block, d=4 units: rows=points of AG(2,3); 12 lines, 2 tripartite graphs per line; each label = (point,line,copy), d/4 each
P=[(x,y) for x in range(3) for y in range(3)]
L=[]
for a,b in((1,0),(0,1),(1,1),(1,2)):
    for c in range(3):L.append([p for p in P if (a*p[0]+b*p[1])%3==c])
assert len(L)==12 and all(len(l)==3 for l in L)
G=[(l,c) for l in range(12) for c in(0,1)]
print('groups per row',{p:sum(p in L[l] for l,c in G) for p in P}.values())
# in units d: group mass 1/4; load per label = 2 groups=1/2
# common row: joint distribution of groups uniform => each label 1/2+1/2 = 1; D_ji=1/4 per linked pair of rows; row sum c_i
for inter in(0,1): print('Theorem 3.1 sum c_i, common row' if inter else 'ordinary row', (2 if inter else 1)*8*0.25)
# E for t blocks (units d^2): block: 24 tripartite graphs, 3*(1/16) each
for t in(2,3): 
    n=8*t+1;e=t*24*3/16;print('t',t,'n',n,'e',e,'n-e',n-e,'S',t*24*3*2/16*(1-.25)) 
