"""Exact profile synthesis, scalar checks and integration. Standard library only."""
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions for the certificate.")

Z = F(39340659122,259133125)
START = 1/(4*Z-10)
SWITCH = F(299,5000)
HALF = F(1,2)
ONE = F(1)
PREC = 10**22

def sign_quad(fun,lo,hi):
    """Exact minimum test for a polynomial of degree at most two."""
    val = fun(0)
    a = (fun(2)-2*fun(1)+val)/2
    b = fun(1)-val-a
    if min(fun(lo),fun(hi)) < 0:
        return False
    return a <= 0 or not lo < -b/(2*a) < hi or 4*a*val >= b*b

def admissible(lo,hi,L):
    """Row prices. Return a rational split or None."""
    assert 0 < lo <= hi <= 1 and 0 < L <= 1
    t = hi
    # (C), decreasing with t after dividing by A and concave in B
    # after clearing. Choose the largest passing grid point by bisection.
    def cap(B):
        return 2*(1-B*B)*(1+t)-L*(1+t-B)*(2+B*(1+t))
    left,right=0,10000
    while right-left>1:
        mid=(left+right)//2
        if cap(F(mid,10000))>=0:
            left=mid
        else:
            right=mid
    cut=F(left,10000)
    assert cap(0)>=0 and cap(cut)>=0
    # (P) at zero, cancel f if positive. Worst t=hi.
    if (2-L*(1+t))*(1+cut) < L*(1+t-cut):
        return None
    # (P) at B/A, replacing 1+t by 1+lo in the increasing term
    # 2(1-L)B(1+t). In the decreasing term take t=hi.
    def potential(B):
        return ((2-L*(1+t))*(1-B)*(1-t*B)
                + (2*(1-L)*B*(1+lo)-L*(1-B))*(1+t-B))
    if sign_quad(potential,cut,ONE):
        return cut
    return None

def synthesize(lo,hi):
    """Find a certified L on the interval, without trusting a float."""
    left,right=1,100001
    while right-left>1:
        mid=(left+right)//2
        if admissible(lo,hi,F(mid,100000)) is None:
            right=mid
        else:
            left=mid
    L=F(left,100000)
    cut=admissible(lo,hi,L)
    assert cut is not None
    return L,cut

def small_log(x):
    assert 1<=x<=2
    v=(x-1)/(x+1)
    p=v
    s=F(0)
    for i in range(26):
        s+=2*p/(2*i+1)
        p*=v*v
    return s, s+2*p/(53*(1-v*v))

@lru_cache(None)
def log_bounds(x):
    x=F(x)
    assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x < F(2)**k:
        k-=1
    lo,hi=small_log(x/F(2)**k)
    a,b=small_log(F(2))
    lo+=min(k*a,k*b)
    hi+=max(k*a,k*b)
    return F((lo*PREC)//1,PREC),F(-((-hi*PREC)//1),PREC)

def log_sum(pieces):
    lo=hi=F(0)
    for weight,x in pieces:
        assert isinstance(weight,F) and isinstance(x,F)
        a,b=log_bounds(x)
        lo+=min(weight*a,weight*b)
        hi+=max(weight*a,weight*b)
    return lo,hi

def integrals(cuts,begin=START):
    left=begin
    for p,q,terms,label in cuts:
        if q is not None and q<=begin:
            continue
        p=max(p,begin)
        assert p==left and (q is None or q>p)
        for k,u,v in terms:
            assert u>0 and v>0
            yield k/u,(1+u/(v*p))/(1+u/(v*q) if q else ONE)
        left=q
    assert left is None

def constant(cuts):
    cost=[(F(493,250),F(1108,1000)),(-F(493,5000),F(768,1000)),
          (ONE,(1+Z*START)/START)]
    cost.extend((-k,x) for k,x in integrals(cuts))
    return log_sum(cost)

def bracket(bounds):
    lo,hi=bounds
    low,high=1,10**15
    while log_bounds(F(high,10**10))[0]<=hi:
        high*=10
    while high-low>1:
        mid=(low+high)//2
        if log_bounds(F(mid,10**10))[0]>hi:
            high=mid
        else:
            low=mid
    assert log_bounds(F(low,10**10))[1]<lo
    assert log_bounds(F(high,10**10))[0]>hi
    return low,high


def refined(step=1000,grid=64):
    yield START,SWITCH,[(F(4),5,10)],"three"
    yield SWITCH,F(19,100),[(HALF,1,1),(HALF,2,1)],"sharp"
    for j in range(19*step//100,30*step//100):
        a,b=F(j,step),F(j+1,step)
        L,B=synthesize(a,b)
        if L >= 2*(2+a)/(4+3*a):
            yield a,b,[(L/2,1,1),(1-L/2,2,1)],"mixed"
        else:
            yield a,b,[(ONE,2,1),(ONE,1,1),(-3*ONE,4,3)],"s=A"
    yield F(3,10),F(1,2),[(ONE,2,1),(ONE,1,1),(-3*ONE,4,3)],"s=A"
    for i in range(-1,5):
        d=F(2)**i
        for j in range(grid):
            a=d*(grid+j)/grid
            b=d*(grid+j+1)/grid
            # B^2+(1+b)B=1. Rational lower bound from bisection.
            y,u=F(0),F(1)
            for _ in range(18):
                m=(y+u)/2
                if m*(1+b+m)<=1:y=m
                else:u=m
            assert y>=0 and y*(1+b+y)<=1
            c=min(a,2*y*(1+y)/(2+b))
            r=c/(2+3*c)
            q=(6+2*c)/(8+3*c)
            terms=[(r,1,1),(q,2,1),(6*(1-r-q),4-3*c,6)]
            for t in (F(0),F(1),F(2)):
                assert sum(k/(u+v*t) for k,u,v in terms)==(
                    1/(2+t)+(2+2*t-c)/((1+t)*(2+t)*(4+6*t-3*c)))
            yield a,b,terms,"tail"
    yield F(32),None,[(F(3,4),2,1),(F(3,2),4,6)],"infinity"
if __name__ == '__main__':
    assert START < SWITCH <= F(1,13)
    assert 1-5*F(19,100)-F(19,100)**3-F(19,100)**4 > 0
    cuts=list(refined())
    assert len(cuts)==498
    interval=bracket(constant(cuts))
    assert interval==(59724304990,59724304991)
    print("498 intervals. 5.9724304990 < C < 5.9724304991")
