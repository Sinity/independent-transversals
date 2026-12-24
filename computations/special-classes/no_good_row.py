"""Theorem A.1 of "When are there at least 2d^n independent transversals?": no good row, exact.

Four rows of labels Y, Y', x, f with the weights y, y, s, 1 and the free weight z (zeta in the paper) in every row; d = 2.
1. The formulas for W_f, W_x, W_Y and the total are compared with the list of all choices.
2. For three values of zeta, flat weights are enclosed in a rational box (Poincare-Miranda), and
   y^2 s > (1 + 2/zeta)^4 on the whole box, so no row is good.
Usage: python3 no_good_row.py
"""
from fractions import Fraction as F
from itertools import product
adj=set()
for i,j in ((0,1),(2,3)):
    for p,q in product((0,1),repeat=2): adj|={((i,p),(j,q)),((j,q),(i,p))}
for i,j in product((0,1),(2,3)): adj|={((i,2),(j,2)),((j,2),(i,2))}
assert all(sum((u,v) in adj for v in product(range(4),range(4)))<=2 for u in product(range(4),range(4)))
CH=[c for c in product(range(-1,4),repeat=4) if not any(c[i]>=0 and c[j]>=0 and ((i,c[i]),(j,c[j])) in adj for i in range(4) for j in range(i))]
def W(y,s,z):
    c=1+z; O=c*c+4*y*c; T=(2*y+s+c)**2-4*y*y
    return (2*y+c)*T+s*O, s*(2*y+s+c)*O, y*(c*T+s*O), O*(2*T-O)
# formulas against the full listing; both sides have degree <= 4 in each of y,s and <= 4 in zeta: grid 5x5x5 decides
for y,s,z in product(range(1,6),repeat=3):
    w=[y,y,s,1,z]; tot=0; lab={}
    for c in CH:
        p=1
        for a in c: p*=w[a]
        tot+=p
        for i,a in enumerate(c): lab[i,a]=lab.get((i,a),0)+p
    f,x,Y,Z=W(y,s,z); assert tot==Z
    for i in range(4): assert lab[i,3]==f and lab[i,2]==x and lab[i,0]==lab[i,1]==Y and lab[i,-1]==z*f
print('formulas agree with the listing of',len(CH),'choices on a 5x5x5 grid (hence identically)')
def certify(z,bits=60):
    g=lambda y,s:(lambda f,x,Y,Z:(1-x/f,1-Y/f))(*W(y,s,z))
    y,s=1/(3*z*z),2/(3*z)
    for it in range(60):
        h=F(1,2**70); a,b=g(y,s); A=g(y*(1+h),s); B=g(y,s*(1+h))
        a1,b1=(A[0]-a)/h,(A[1]-b)/h; a2,b2=(B[0]-a)/h,(B[1]-b)/h; D=a1*b2-a2*b1
        p=-(a*b2-a2*b)/D; q=-(a1*b-a*b1)/D; m=max(abs(p),abs(q)); t=min(F(1),F(1,4)/m) if m else 1
        r=lambda v:F(round(v*2**160),2**160); y=r(y*(1+t*p)); s=r(s*(1+t*q))
        if m<F(1,2**66): break
    # Poincare-Miranda on y(1+p), s(1+q), |p|,|q|<=w, for the combinations inv*(f-x, f-Y) expanded exactly
    w=F(1,2**bits); I=((b2/D,-a2/D),(-b1/D,a1/D))
    def P(i,j,k): return {(i,j):F(k)}
    def add(*A):
        o={}
        for a in A:
            for k,v in a.items(): o[k]=o.get(k,0)+v
        return o
    def mul(A,B):
        o={}
        for (i,j),u in A.items():
            for (k,l),v in B.items(): o[i+k,j+l]=o.get((i+k,j+l),0)+u*v
        return o
    sc=lambda A,k:{e:v*k for e,v in A.items()}
    Yp={(0,0):y,(1,0):y}; Sp={(0,0):s,(0,1):s}; c=P(0,0,1+z); two=sc(Yp,2)
    O=add(mul(c,c),mul(sc(Yp,4),c)); u=add(two,Sp,c); T=add(mul(u,u),sc(mul(Yp,Yp),-4))
    f=add(mul(add(two,c),T),mul(Sp,O)); x=mul(mul(Sp,u),O); Yw=mul(Yp,add(mul(c,T),mul(Sp,O))); f0=f[0,0]
    ok=True
    for row,main in zip(I,((1,0),(0,1))):
        E=add(sc(add(f,sc(x,-1)),row[0]/f0),sc(add(f,sc(Yw,-1)),row[1]/f0))
        ok&= E[main]*w>sum(abs(v)*w**(i+j) for (i,j),v in E.items() if (i,j)!=main)
    ratio=(y*(1-w))**2*s*(1-w)/(1+2/z)**4      # lower bound on the box, > 1 means bad
    print('zeta=%s share=%s flat weights exist: %s  y=%.8g s=%.8g  y^2 s/(1+2/zeta)^4 >= %.6f  every row bad: %s'%(z,z/(4+z),ok,y,s,ratio,ok and ratio>1))
for z in (F(1,250),F(1,2500),F(1,10**6)): certify(z)
