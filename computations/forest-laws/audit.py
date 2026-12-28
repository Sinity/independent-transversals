"""Independent exact proof of the scalar inequality. No numpy or original verifier."""
from math import comb
from fractions import Fraction


class Poly(dict):
    """Integer coefficients of x^i y^j."""
    def __add__(self, rhs):
        p = Poly(self)
        for k, a in aspoly(rhs).items():
            p[k] = p.get(k, 0) + a
        return p

    __radd__ = __add__

    def __mul__(self, rhs):
        p = Poly()
        for (i,j),a in self.items():
            for (k,l),b in aspoly(rhs).items():
                key = (i+k,j+l)
                p[key] = p.get(key, 0) + a*b
        return p

    __rmul__ = __mul__

    def __sub__(self, rhs):
        return self + (-1)*rhs

    def __rsub__(self, lhs):
        return lhs + (-1)*self


def aspoly(v):
    return v if isinstance(v, Poly) else Poly({(0,0): v})


def pair(branch):
    # x=2c, H=y(4-3x)/2, D=(4-x)/2. Work with M directly, scaled by 360 D.
    x=Poly({(1,0):1})
    y=Poly({(0,1):1})
    h=y*(4-3*x)                      # 2H
    d=4-x                            # 2D
    tenA=5*(h+x) if branch==0 else 12
    b=180*d
    a=b+30*x*d+60*h-tenA*x*(2-x)     # 360 D M
    # T = L/N. For each of the two bounds, clear factors in T minus that bound.
    L=d*(4+h)
    N=2*(8+h)
    f=(L*b-N*a)*(4+h)+2*x*b*N
    g=4*L*b*a-N*(4*a*a-5*x*b*a+4*x*b*b)
    return f,g


def substitution(n, k, i, denom):
    """Coefficients after x=(i+(i+1)X)/(denom*(1+X)), clearing denom^n(1+X)^n."""
    return [denom**(n-k)*sum(comb(k,r)*i**(k-r)*(i+1)**r*comb(n-k,j-r)
             for r in range(max(0,j-n+k),min(k,j)+1)) for j in range(n+1)]


def positive(p,i,j,d):
    # A nonnegative polynomial in X,Y>=0 proves the result on the closed box by continuity.
    a,b=(max(k[s] for k in p) for s in (0,1))
    tx=[substitution(a,u,i,d) for u in range(a+1)]
    ty=[substitution(b,v,j,d) for v in range(b+1)]
    for m in range(a+1):
        for n in range(b+1):
            if sum(t*tx[u][m]*ty[v][n] for (u,v),t in p.items()) < 0:
                return False
    return True


def audit(branch):
    f,g=pair(branch)
    stack=[(0,0,1)]
    area=Fraction(0)
    count=[0,0]
    depth=0
    while stack:
        i,j,d=stack.pop()
        if positive(f,i,j,d):
            which=0
        elif positive(g,i,j,d):
            which=1
        else:
            if d>=2**15:
                raise ArithmeticError((i,j,d))
            stack.extend((2*i+u,2*j+v,2*d) for u in range(2) for v in range(2))
            continue
        count[which]+=1
        depth=max(depth,d.bit_length()-1)
        area+=Fraction(1,d*d)
    if area!=1:
        raise ArithmeticError('cover')
    print('branch',branch,'quadrants',count,'depth',depth,'area',area)


if __name__=='__main__':
    audit(0)
    audit(1)
