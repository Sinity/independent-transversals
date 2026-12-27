"""Exact local graph and coefficient checks for the six-row proof."""
from itertools import combinations as choose
from sympy import symbols, expand, Rational as Q
V=set(range(4)); pairs=list(choose(range(4),2));seen=set()
for k in range(7):
    for edges in choose(pairs,k):
        adj={v:set() for v in V}
        for a,b in edges:adj[a].add(b);adj[b].add(a)
        P=X=Y=0
        for v in V:
            for a,b in choose(adj[v],2):
                if a in adj[b]:continue
                t,=V-{v,a,b}
                X+=(t in adj[a])+(t in adj[b]); Y+=t in adj[v]
        for x,y in edges:
            P+=sum(a!=b for a in adj[x]-{y} for b in adj[y]-{x})
        # At least three edges on four vertices give connectivity iff no isolates.
        b=sum((-1)**(j-3)*sum(len(set(sum(z,())))==4 for z in choose(edges,j)) for j in range(3,k+1))
        assert 6*P+3*X+4*Y>=12*b
        if b:seen.add((k,b,P,X,Y))
assert seen=={(3,1,1,2,0),(3,1,0,0,3),(4,2,2,2,2),(4,3,4,8,0),(5,4,6,4,2),(6,6,12,0,0)}
z=symbols('z'); n=8+z
J=(n-4)*(n-5)/2
A=4*J-(n-6)/3
D0=16*(n-2)*(n-3)*(n-4)*(n-5)/24-4*n/3-2-A*(n-Q(1,2))
C0=8*(n-3)*(n-4)*(n-5)/6-2*(n-5)*(n-3)-22*J/3-Q(4,3)
H0=A/2-n/3-1
assert expand(D0)==2*z**4/3+10*z**3+152*z**2/3+605*z/6+Q(157,3)
assert expand(C0)==4*z**3/3+31*z**2/3+21*z+Q(14,3)
assert expand(H0)==z**2+13*z/2+8
assert expand(2*J+Q(2,3)-(A/2+1))==z/6
print('64 graphs verified. Coefficients',*[expand(h) for h in (D0,C0,H0)])
