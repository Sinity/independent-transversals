from fractions import Fraction as F
from itertools import combinations
from math import comb,log,lcm
def E(ent,base=2):
    k=len(ent);return sum(log(base-sum(c))/((k+1)*comb(k,s)) for s in range(k+1) for c in combinations(ent,s))
def exact8(ent):  # exp(8 g)>=2 in integers/fractions; group equal subsets
    k=len(ent);from collections import Counter
    C=Counter()
    for s in range(k+1):
        for c in combinations(ent,s): C[2-sum(c,F(0))]+=F(8,(k+1)*comb(k,s))
    L=lcm(*[w.denominator for w in C.values()]);n=d=1
    for v,w in C.items(): e=int(w*L); n*=v.numerator**e; d*=v.denominator**e
    return n>=d*2**L, L
def ent(c,q):
    m=c//q; r=c-m*q; return [q]*int(m)+([r] if r else [])
for q,c in((F(1),F(147,100)),(F(1,2),F(152,100)),(F(1,3),F(155,100)),(F(1,4),F(156,100)),(F(1,8),F(158,100))):
    x=[float(v) for v in ent(c,q)]
    y=[float(v) for v in ent(c+F(1,100),q)]
    print(q,float(c),'8g-log2=',8*E(x)-log(2),'next 0.01:',8*E(y)-log(2), 'exact',exact8(ent(c,q)))
g=lambda c:(2*log(2)+2*log(2-c)+log(3-c))/6
print('g(1.58),g(1.59)',g(1.58),g(1.59))
h=lambda c:(2*log(2)-2-(2-c)*log(2-c)+(2-c))/c
print('limit mean',h(1.73),h(1.737),h(1.74))
def ok(e,f): return (2-e)*(2-e-f)>=1 if f<=1 else (e+f<2 and (2-e)**2*(2-e-f)**2*(1-e)*(3-e-f)>=1)
for e in(F(0),F(1,4),F(1,2),F(1)):
    fs=[F(i,600) for i in range(1200) if e+F(i,600)<2 and ok(e,F(i,600))]
    print('e',e,'largest f',float(max(fs)),'interval', len(fs)==max(fs)*600+1)
