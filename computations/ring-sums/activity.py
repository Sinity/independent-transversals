"""Section 7.2 of The ring minimizes weighted sums. Python 3, exact arithmetic.
Developed with AI under Sinity's direction. All decimals are rationals.
Run with assertions enabled. No data files or external packages.
"""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

JOIN = F(".627973")
END = F(".63")
SCALE = 10**12


def up(x):
    return F(-(-x*SCALE // 1), SCALE)


def exp_hi(x):
    # Taylor through order 14 plus a geometric bound starting at 15.
    assert 0 <= x < 2
    s = 1/(1-x/16)
    for i in range(15, 0, -1):
        s = 1 + x*s/i
    return s


def loss(l, h, start):
    """Enclose (21) to (26) at u=1, on [l,h]."""
    assert F(".5") <= l < h <= JOIN
    a, A = 1-h, 1-l
    # Lower b, upper b and upper M. Before .569 take b=1-r.
    middle = h <= F(".569")
    if middle:
        b, top, M = a, A, up(h/(1-h*h))
    else:
        assert l >= F(".569")
        b = start
        while b >= F(".225"):
            M = up(1/(h+1/h-2+2*b))
            if b*exp_hi(M) <= 1:
                break
            b -= F(".0001")
        assert F(".225") <= b <= a and (1-b)**2 >= b and b*exp_hi(M) <= 1
        top = b
    # An upper bound for Theta(M) and, when needed, the second test in (21).
    theta = 2*M**11/factorial(13)/(1-M/14)
    for j in range(3, 13):
        term = A*h**j + (A**j if j%2 else -a**j)
        theta += max(0, term)*M**(j-2)/factorial(j)
    theta = up(theta)
    if middle:
        assert (A*h*h-a*a)/2+theta <= 0

    # d[j] bounds d_j above. The iteration is increasing in both inputs.
    d = [h]
    for j in range(10):
        d.append(up(h*h*d[-1]/(1+h*d[-1])))
    eta = F(".13")
    g = up(h*M/(1+h*M))
    assert 2*d[2] <= eta <= min(l/(1+h*h), l*(1-h*h))
    assert eta*exp_hi((1-b)*M) <= 1-top
    assert h*M*(A-b+d[2])+eta*exp_hi(h*M) <= l-d[2]
    assert 0 < 2*g < 1

    # Iterate through m=9 and use a common upper bound from m=10 on.
    peak = simple = v = w = F(0)
    for m in range(2, 11):
        U = 1/up(1/l-l+d[m-1])
        H = A-b+d[m-1]
        assert 0 < U <= M and H >= 0
        K = ((A+d[m])*h*h-a*a)/2
        cov = 0
        if m > 2:
            K += (1+h*h)*d[m-1]/2
            factor = F(m-2,m) if m < 10 else 1
            K += factor*(theta+d[m]*h**3*M/(6*(1-h*M/4)))
            cov = h*g*(M-U)*H
        q = up((max(0,K)*M*M+cov)/(1+l*U))
        if m < 10:
            v = up(q+g*min(2*v,v+H))
            w = up(q+2*g*w)
        else:
            v = max(peak, min(q/(1-2*g), (q+g*H)/(1-g)))
            w = max(simple,q/(1-2*g))
            assert q+g*min(2*v,v+H) <= v and q+2*g*w <= w
        peak = max(peak,v)
        simple = max(simple,w)
    return up(peak*M*(h-l)/l), up(simple*M*(h-l)/l), b


def before_join():
    l, first, second = F(".5"), F(0), F(0)
    b = F(".38")
    for stop in (F(".569"), F(".619"), JOIN):
        while l < stop:
            h = min(l+F(".00005"), stop)
            both, plain, current = loss(l, h, b)
            if l >= F(".569"):
                b = current
            first += plain
            second += both
            l = h
        print("through", stop, "S only", first, "S + 2D", second)
        if stop == F(".619"):
            assert first <= F(".004370")
    assert second <= F(".005907")


def gain():
    """Lower sums for the two rates in (20) with the two-stage charge."""
    D = S = F(0)
    for i in range(2500):
        l, h = F(i,5000), F(i+1,5000)
        a, A = 1-h, 1-l
        L = h/(1-h*h)
        d = h**5/(1+h*h+h**4)
        K = (a*a-(A+d)*h*h-(1+h*h)*d)/2
        K -= ((A+d)*h**3+A**3)*L/(6*(1-L/4))
        chi = F(1,2)-L/3-max(0,h+2*L/3-F(1,2))**2/(2*L)
        assert K > 0 and chi >= F(7,54)
        E = exp_hi(h*L)
        gamma = l*((1-h**4)/E-h**4)
        assert gamma >= 0
        # U_2/c = r^2. The S rate increases with the sum of the prices.
        p = K*l*l/E + a*chi*(l/(1+l*l))**2
        D += (SCALE*gamma) // ((1+2*d*L)*(1+h*h))
        S += (SCALE*p) // ((1+2*d*L)*(1-l*l)*(1+2*(d+p)*L))
    D, S = D/(5000*SCALE), S/(5000*SCALE)
    print("gain D and S", D, S)
    assert D >= F(".09241") and S >= F(".01214")


# The last interval. Compute only with polynomials after clearing positive
# denominators, so even v = 0 involves no limiting numerical evaluation.
class Poly(dict):
    """Sparse rational polynomial in two variables, indexed by exponents."""

    def __add__(self, other):
        out = self.copy()
        for ij, c in polynomial(other).items():
            out[ij] = out.get(ij, 0) + c
        return Poly((ij, c) for ij, c in out.items() if c)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return other + (-1)*self

    def __mul__(self, other):
        other = polynomial(other)
        out = {}
        for (i,j), x in self.items():
            for (k,l), y in other.items():
                key = (i+k,j+l)
                out[key] = out.get(key, 0) + x*y
        return Poly((ij, c) for ij, c in out.items() if c)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out = polynomial(1)
        for _ in range(n):
            out = out*self
        return out


def polynomial(x):
    if isinstance(x, Poly):
        return x
    assert isinstance(x, (int, F))
    return Poly({(0,0): F(x)}) if x else Poly()


def basis(n, a, b):
    # Row i contains the coefficients of (a+b*s)^i (1+s)^(n-i).
    assert a < b
    return [[sum(comb(i,j)*a**(i-j)*b**j*comb(n-i,k-j)
                 for j in range(max(0,k-n+i),min(i,k)+1))
             for k in range(n+1)] for i in range(n+1)]


def check_box(p, left, right, bottom=0, top=1):
    """Nonnegative homogeneous coefficients, including the endpoint faces."""
    m, n = map(max, zip(*p))
    X, Y = basis(m, left, right), basis(n, bottom, top)
    for k in range(m+1):
        for l in range(n+1):
            c = sum(a*X[i][k]*Y[j][l] for (i,j),a in p.items())
            assert c >= 0, (left,right,bottom,top,k,l,c)
    return (m+1)*(n+1)


LOW, HIGH, TMAX = map(F, (".2173",".2204","4.603"))
CUT, FLOOR, G = map(F, (".55",".021",".4"))
HMAX, A, K, SLACK = map(F, ("1.37","1.36",".95",".026"))
RATE = F("2.89")
U, BVAR = Poly({(1,0): F(1)}), Poly({(0,1): F(1)})


def propagation():
    assert LOW <= END+1/END-2 <= JOIN+1/JOIN-2 <= HIGH and 1/LOW <= TMAX
    assert END**2 <= G and 1-END == F(".37")
    tops = list(map(F, (".55",".436",".396",".382",".376",".374")))
    floors = list(map(F, (".54",".29",".21",".17",".021",".021")))
    assert 1-1/(2+LOW) >= floors[0]
    R = F(0)
    for m,(a,b) in enumerate(zip(tops, floors), 1):
        R = 1/(JOIN+1/JOIN-R)
        assert 1-R <= a
        if m > 1:
            assert (a-b)/(LOW+2*b) <= (F(".4") if m <= 4 else HMAX)
            assert ((2+LOW)**2-4)*R >= F(".45")*(HIGH+2*a)
    v = 1-CUT
    assert v**3 <= 4*F(".45")*(1-v*v)*SLACK/G
    V = F("1.814")
    w = F(".9")
    for m in (3,4,5):
        w = F(".9")+G*(w+F(".4"))
        assert w <= V
    assert F(".54")+G*(V+HMAX) <= V <= RATE*JOIN
    print("loss rate from", JOIN, "to", END, "at most", RATE)


def pade(t):
    # N/D = P(tv), delta = (D-N)/v.
    s = t*U
    N = 60-36*s+9*s*s-s**3
    D = 60+24*s+3*s*s
    delta = t*(60-6*s+s*s)
    assert D-N == U*delta
    return N,D,delta


def dominant(B, cap, q):
    v, b = U, BVAR
    u = 1-v
    L = LOW+u
    M = L+(1+v)*b
    J = u*(1+v)*b
    N0 = LOW+1+b
    N1,D1,delta1 = pade(A)
    N2,D2,delta2 = pade(TMAX)
    # x = xn/xd, Y = yn/(xd D1), H = hn/(N0 xd D1).
    xn, xd = 2*F(".99")*J*N2, L*M*D2
    yn = LOW*xd*D1+2*LOW*N1*M*D2+xn*D1
    hn = ((HIGH*M*D2*delta1+J*D1*delta2)*N0
          - F(".99")*(LOW+2*b)*L*D1*D2)
    assert (LOW+CUT)/(HIGH+CUT) >= F(".995") and F(".995")**2 >= F(".99")
    assert SLACK+2*HMAX*max(0,K*B/(8*LOW)-G) <= 2*q*CUT
    count = 0
    for j in (0,1):
        # Clear the two denominator factors in the difference of f values.
        den = (LOW*N0+2*(LOW+b))*(yn+4*j*v*v*xn*D1)
        num = B*(hn-2*j*v*xn*D1*N0)
        room = (q*(1+u-j*v)-SLACK)*den-num
        # Both alternatives in the positive part.
        scale = 8*(LOW*xd+xn)
        slope = room*scale-2*HMAX*den*(K*B*xd-G*scale)
        for p in (room,slope):
            count += check_box(p,0,1-CUT,FLOOR,cap)
    return count


def signs():
    # log(1+s) <= s*(s^2+21s+30)/(9s^2+36s+30).
    # Subtract this majorant from s-4u^2 at s=TMAX*u and divide by u^2.
    s = TMAX*U
    saving = TMAX**2*(8*s+15)-4*(9*s*s+36*s+30)
    count = check_box(saving,0,1-CUT)
    x = F("2.1")
    assert TMAX*(1-CUT) <= x and 60-36*x+9*x*x-x**3 > 0

    # d(u,b) <= num/den(b), after replacing z by LOW.
    u, b = U, BVAR
    s = (1/LOW)*u
    num = (1+s)*(s*s+21*s+30)

    def den(b):
        return (9*s*s+36*s+30)*(LOW+u+(2-u)*b)

    for start,M,end in ((".021","3.857",".021"), (".54","1.23",".29"),
                        (".29","1.55",".21"), (".21","1.77",".17")):
        p = F(M)*den(F(start))-num
        count += check_box(p,0,F(".4"))+check_box(p,F(".4"),1)
        assert F(end)*exp_hi(F(M)/2)**2 <= 1

    # Substitute epsilon >= err/base on b <= .37, clipping larger b first.
    err, base = (2-u)*(F(".37")-b), HIGH+2*b
    secondary = (A*base+K*err)*den(b)-num*base
    cuts = [FLOOR,F(".1"),F(".24"),F(".37")]
    for l,h in zip(cuts,cuts[1:]):
        count += check_box(secondary,0,1-CUT,l,h)
    for top,cap,q,X in ((".436",".55",".9",".829"), (".374",".377",".54",".983")):
        top,cap,q,X = map(F,(top,cap,q,X))
        B = HIGH+2*top
        assert top*exp_hi(X) <= 1
        diffuse = (X*base+(8*LOW/B)*(G*err+q*(1-u)*base))*den(b)-num*base
        cuts = [FLOOR,F(".17"),F(".25"),F(".37")]
        for l,h in zip(cuts,cuts[1:]):
            count += check_box(diffuse,0,CUT,l,h)
        count += dominant(B,cap,q)
    assert count == 530
    print("nonnegative polynomial coefficients", count)


def stability():
    for t,r,D,S in [("4.25",".619",".09",".0077"),
                    ("4.54",".628061",".080",".0059"),
                    ("4.55",".628376",".078",".005"),
                    ("4.56",".628700",".076",".0041"),
                    ("4.562",".628760",".076",".0039"),
                    ("4.6",".629941",".0692",".00054"),
                    ("6300/1369",".63",".0688",".00037")]:
        r = F(r)
        assert r/(1-r)**2 >= F(t)
        if r == F(".619"):
            d,s = F(0),F(".004370")
        else:
            assert JOIN < r <= END
            s = F(".005907")+RATE*(r-JOIN)
            d = 2*s
        assert F(".09241")-d >= F(D) and F(".01214")-s >= F(S)
        assert 0 < F(D) <= F(".09") and F(S) > 0
        print("through t =", t, "D and S coefficients at least", D, S)


if __name__ == "__main__":
    gain()
    before_join()
    propagation()
    signs()
    stability()
