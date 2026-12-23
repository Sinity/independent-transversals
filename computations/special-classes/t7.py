# order-average bound: caps, exact comparison of rational powers; and small exact tests
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, lcm, log, factorial
import random
def terms(ent):              # list of (value 2-S, weight): position of the row uniform among k+1
    k=len(ent); out=[]
    for s in range(k+1):
        for c in combinations(range(k),s):
            out.append((2-sum((ent[i] for i in c),F(0)),F(1,(k+1)*comb(k,s))))
    return out
def ok(ent,n):               # exp(n*g) >= 2 exactly
    t=terms(ent); L=lcm(*[(w*n).denominator for _,w in t]); p=F(1)
    if min(v for v,_ in t)<=0: return False
    for v,w in t: p*=v**int(w*n*L)
    return p>=F(2)**L
def ext(c,q):
    k=c//q; r=c-k*q; return [q]*int(k)+([r] if r else [])
for q in (F(1),F(1,2),F(1,3),F(1,4),F(1,8)):
    c=F(100,100)
    def g(c): return sum(float(w)*log(v) for v,w in terms(ext(c,q)))
    while 8*g(c+F(1,1000))>log(2): c+=F(1,1000)
    z=c
    while z+F(1,1000)<2 and g(z+F(1,1000))>0: z+=F(1,1000)
    print('cap',q,'n>=8: c=',float(c),' zero of g:',float(z), 'exact check at floor2:', ok(ext(F(int(c*100),100),q),8) if q>=F(1,4) else '-',int(c*100)/100)
random.seed(5); bad=tests=0; worst=9
for _ in range(1500):
    n=random.choice([3,4,5]); d=random.choice([1,2,3]); m=2*d
    nb={(i,a):set() for i in range(n) for a in range(m)}
    V=list(nb)
    for _ in range(random.randint(1,40)):
        u,v=random.sample(V,2)
        if u[0]!=v[0] and len(nb[u])<d and len(nb[v])<d: nb[u].add(v); nb[v].add(u)
    D={(j,i):F(max(len([x for x in nb[(j,a)] if x[0]==i]) for a in range(m)),d) for i in range(n) for j in range(n) if i!=j}
    N=sum(all((j,x[j]) not in nb[(i,x[i])] for i in range(n) for j in range(i)) for x in product(range(m),repeat=n))
    best=F(0)
    for o in permutations(range(n)):
        p=F(1)
        for t,i in enumerate(o): p*=max(F(0),2-sum((D[j,i] for j in o[:t]),F(0)))
        best=max(best,p)
    tests+=1; Z=F(N,d**n); bad+= Z<best
    if best: worst=min(worst,Z/best)
print(tests,'bad',bad,'least Z/best',float(worst))
