#!/usr/bin/env python3
"""Exact check of certificate.json (fractions only): the last step of Lemma 6.3(a) for three rows, for 1/100 <= u <= 1/2; identity (A.10) there.

Notation of Appendix A.2, with A = 1: a_i deficits, c_i integrals of 1 - degree, sum c_i = 1 - 2u, p_i = u + a_i + c_i,
h_i = c_i - c_i^2/2, D the mass of the triangles, w_i = D + t_i with t_i >= 0, K = w_1 + w_2 + w_3 - D, Z as in (A.6).
Known to be >= 0:
  L  = Z - L_1                                                             (A.7)
  W  = w_2 + w_3 + h_2 + h_3 - p_1 (1 - p_1)                               (A.8)
  P  = sum (1 + a_i + c_i) w_i + sum_{i<j} w_i w_j - 3D/2 + sum h_i - sum p_i (1 - p_i)                (A.9)
Claim: goal = Z - (1 - 2u/3 + u^2/6) >= 0.
Certificate: den * goal + S(sum m * goal) - S(sum m * L) - S(sum m * W) - S(sum m * P) has only coefficients >= 0, where the sums
run over the listed monomials m with their integer weights and S is the mean over the six permutations of the rows.
Barycentric variables: a_1,a_2,a_3 (sum 1) and g_1,g_2,g_3,V (sum 1) with c_i = (1-LO) g_i, 2u = LO + (1-LO) V, LO = 1/50."""
import json,os,random
from fractions import Fraction as Q
from itertools import permutations
from collections import defaultdict
here=os.path.dirname(os.path.abspath(__file__)); X=json.load(open(os.path.join(here,'certificate.json'))); LO=Q(X['LO']); N=11
def con(k): return {(0,)*N:Q(k)}
def var(i): return {tuple(int(j==i) for j in range(N)):Q(1)}
def add(*ps):
    r=defaultdict(Q)
    for p,s in ps:
        for e,x in p.items(): r[e]+=s*x
    return {e:x for e,x in r.items() if x}
def mul(p,q):
    r=defaultdict(Q)
    for e,x in p.items():
        for f,y in q.items(): r[tuple(map(int.__add__,e,f))]+=x*y
    return {e:x for e,x in r.items() if x}
def deg(e): return sum(e[:3]),sum(e[3:7])
SA=add(*[(var(i),1) for i in range(3)]); SC=add(*[(var(i),1) for i in range(3,7)])
def hom(p,da,dc):
    out={}
    for e,x in p.items():
        q={e:x}
        for _ in range(da-deg(e)[0]): q=mul(q,SA)
        for _ in range(dc-deg(e)[1]): q=mul(q,SC)
        out=add((out,1),(q,1))
    return out
def generators(a,c,u,t,D,add,mul,con):
    w=[add((D,1),(x,1)) for x in t]; one=con(1); half=Q(1,2)
    p=[add((u,1),(a[i],1),(c[i],1)) for i in range(3)]; h=[add((x,1),(mul(x,x),-half)) for x in c]; q=[add((x,1),(mul(x,x),-1)) for x in p]
    Z=add((one,1),(u,-1),(mul(mul(a[0],a[1]),a[2]),-1),*[(mul(a[i],c[i]),1) for i in range(3)],*[(x,1) for x in w],(D,-1))
    L=mul(p[0],add((mul(add((con(2),1),(a[0],-1)),add((one,1),(u,-1))),1),(mul(add((one,1),(a[0],-1)),c[0]),-1)))
    return {'goal':add((Z,1),(one,-1),(u,Q(2,3)),(mul(u,u),-Q(1,6))),'L0':add((Z,1),(L,-1)),
     'W0':add((w[1],1),(w[2],1),(h[1],1),(h[2],1),(q[0],-1)),
     'P':add(*[(mul(add((one,1),(a[i],1),(c[i],1)),w[i]),1) for i in range(3)],*[(mul(w[i],w[j]),1) for i,j in ((0,1),(0,2),(1,2))],
             (D,-Q(3,2)),*[(x,1) for x in h],*[(x,-1) for x in q])}
a=[var(i) for i in range(3)]; c=[mul(con(1-LO),var(3+i)) for i in range(3)]; u=mul(con(Q(1,2)),add((con(LO),1),(var(6),1-LO)))
G=generators(a,c,u,[var(7+i) for i in range(3)],var(10),add,mul,con)
def act(e,s):
    r=[0]*N; r[6]=e[6]; r[10]=e[10]
    for i in range(3): r[s[i]]=e[i]; r[3+s[i]]=e[3+i]; r[7+s[i]]=e[7+i]
    return tuple(r)
S3=list(permutations(range(3))); canon=lambda e: min(act(e,s) for s in S3)
tot=defaultdict(Q)
for e,x in hom(G['goal'],5,4).items(): tot[canon(e)]+=X['den']*x
for n,m,k in X['M']:
    assert k>0 and min(m)>=0
    for e,x in hom(G[n],5-deg(m)[0],4-deg(m)[1]).items(): tot[canon(tuple(map(int.__add__,e,m)))]+=x*(k if n=='goal' else -k)
assert min(tot.values())>=0
# the polynomials against a direct evaluation at random points
num=lambda *ps: sum(x*s for x,s in ps)
for _ in range(20):
    r=[Q(random.randint(1,9)) for _ in range(11)]; sa=sum(r[:3]); sc=sum(r[3:7]); r=[x/sa for x in r[:3]]+[x/sc for x in r[3:7]]+r[7:]
    ev=lambda p: sum(x*__import__('math').prod(v**k for v,k in zip(r,e)) for e,x in p.items())
    H=generators(r[:3],[(1-LO)*x for x in r[3:6]],(LO+(1-LO)*r[6])/2,r[7:10],r[10],num,lambda x,y:x*y,Q)
    assert all(H[n]==ev(G[n]) for n in G)
print('PROVED for 1/100 <= u <= 1/2:',len(X['M']),'terms',{n:sum(1 for t in X['M'] if t[0]==n) for n in ('L0','W0','P','goal')},'coefficients',len(tot),'all >= 0')
