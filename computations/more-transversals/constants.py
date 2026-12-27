"""Rational proofs of all numerical claims in paper/more-transversals.pdf (standard library only).
Every logarithm is enclosed between two rational numbers; no floating point is used in a test."""
from fractions import Fraction as Q
from functools import lru_cache
from math import exp

def near(x):                                   # log x = 2 atanh((x-1)/(x+1)) for 1 <= x <= 2
    t = (x-1)/(x+1)
    y = sum(2*t**k/k for k in range(1, 41, 2))
    return y, y+2*t**41/(41*(1-t*t))
l2, u2 = near(Q(2))

@lru_cache(None)
def enclose(x):
    x, k = Q(x), 0
    assert x > 0
    while x < 1: x, k = 2*x, k-1
    while x > 2: x, k = x/2, k+1
    a, b = near(x); s = 10**18
    a += min(k*l2, k*u2); b += max(k*l2, k*u2)
    return Q((a*s)//1, s), -Q((-b*s)//1, s)
def lo(x): return enclose(x)[0]
def hi(x): return enclose(x)[1]

# ---- Section 1: F(d)
c = [Q(1), Q(3), Q(6), Q(37, 3)]
def log_F(d):
    """rational lower bound for log F(d)"""
    K = [(k+2)*d-(k+1) for k in range(4)]
    value = lambda k, t: (k+1)*(d-1)/(c[k]*t+K[k])
    cuts = {Q(1)}
    for i in range(4):
        for j in range(i):
            den = (i+1)*c[j]-(j+1)*c[i]
            if den and ((j+1)*K[i]-(i+1)*K[j])/den > 1: cuts.add(((j+1)*K[i]-(i+1)*K[j])/den)
    cuts = sorted(cuts); total = Q(0)
    for a, b in zip(cuts, cuts[1:]+[None]):    # between two cuts one k is the largest
        k = max(range(4), key=lambda k: value(k, (a+b)/2 if b else 2*a))
        total += Q((k+1)*(d-1), K[k])*(lo(1+K[k]/(c[k]*a))-(hi(1+K[k]/(c[k]*b)) if b else 0))
    return total
C0 = Q('7.629')
table = {3: '2.120', 5: '3.031', 10: '5.011', 50: '17.10', 100: '29.58', 1000: '185.7', 5000: '672.9'}
for d, f in table.items():
    assert log_F(d) > hi(Q(f)); print('F(%d) >= %s' % (d, f), '  computed bound', round(exp(log_F(d)), 4))
for d in range(3, 5709):
    f = log_F(d)
    assert f > hi(Q(d)/C0) and f > Q(d-1, 2*d-1)*hi(Q(2*d))
assert all(Q(d)/C0 > 0 and (Q(d)/C0)**2 > 2*d for d in (117, 5709))   # and the quotient grows with d
print('F(d) is the largest of the four bounds for 3 <= d <= 5708')

# ---- Section 5: the stages
r, w, eta, D = Q('1.05'), Q('1.108'), Q(1, 10**6), Q('.0986')
z0, a, R, lam = Q('7.69'), Q('.0571'), Q('.768'), Q('.2033')
def nu(j): return r**j/D*(((r-1)*(z0+a*j)+a*r)/(1-r/w)+(r-1)*a*(r/w)/(1-r/w)**2)
assert nu(0) == Q(398549539, 4146130) and nu(1)/r-nu(0) == Q(158167, 285940)
def stage(j, tail):
    """upper bound for F'_j, or for the simplified number if tail"""
    d, z = D*r**(-j), z0+a*j
    v = 2*hi(z)+1-lo(1-eta)
    F = (v if tail else v*(1-d)-2*(1-d)*lo(1-d))-z-lo(d)+d*(hi(2*nu(j))+20*hi(w))
    if tail: return F
    e = Q('.38')*d
    return F-(2*z/d-2*(1-d))*lo(1+e)+(2-d)*(z/d)*e
for j in range(221):
    f = stage(j, j == 220)
    assert f < -Q(j+1, 100000)
    if j in (0, 1, 2, 219, 220): print('stage', j, 'exponent below', round(float(f), 6))
assert a-2*a/(z0+a*220)-hi(r) > Q(1, 100000)
assert hi(nu(1)/nu(0)) < (r-1)*(lo(2*nu(0))+20*lo(w))
assert nu(0) < 2*z0/D and nu(1)/r-nu(0) < 2*a/D                       # nu_j <= 2 K_j
assert (z0-1)/D > 67 > hi(2/eta) and 67 > hi(4/D) and 67*(r-1) > hi(r)

# ---- Section 6: the constant
def prim(x, up): return x*((hi(x) if up else lo(x))-1)                 # primitive of log
lines = [(2, Q(1)), (3, Q(3)), (4, Q(6)), (5, Q(37, 3))]               # h = max (p x - 1)/q
ends = [Q(1), Q(2, 3), Q(1, 2), Q(19, 58), lam]
I = prim(Q(1), True)-prim(lam, False)
for (p, q), x, y in zip(lines, ends, ends[1:]):
    for t in (x, y): assert (p*t-1)/q == max((m*t-1)/n for m, n in lines) > 0
    I += (prim(p*y-1, True)-prim(p*x-1, False))/p+(x-y)*hi(q)
Z = z0/D+R*nu(0)
assert Z == Q(39340659122, 259133125)
log_C = I+lam*hi(Z)-D*lo(R)+20*D*hi(w)
assert log_C < Q('2.03193') < lo(C0)
print('log C <', float(log_C), ' C < 7.629')
