"""All constants of Appendix A of "Avoiding conflicts up to load one half", with rational interval arithmetic (outward bounds for log; no floating point in any check)."""
from fractions import Fraction as Q
def cut(x,up,D=10**40):
    n=x.numerator*D; return Q(-(-n//x.denominator) if up else n//x.denominator,D)
def log(x):
    """(lower, upper) for log x, x>0 rational: x=2^e*m, log m = 2 atanh((m-1)/(m+1))"""
    x=Q(x); e=0
    while x>Q(4,3): x/=2; e+=1
    while x<Q(2,3): x*=2; e-=1
    def at(t):                       # |t|<=1/3; atanh t
        s=Q(0); p=t; t2=cut(t*t,True); 
        s=sum((t**(2*k+1)/(2*k+1) for k in range(30)),Q(0)); err=abs(t)**61/(61*(1-t*t)); return s-err,s+err
    a=at((x-1)/(x+1)); b=at(Q(1,3))
    lo=2*a[0]+(2*e*b[0] if e>=0 else 2*e*b[1]); hi=2*a[1]+(2*e*b[1] if e>=0 else 2*e*b[0])
    return cut(lo,False),cut(hi,True)
def add(*I): return sum(i[0] for i in I),sum(i[1] for i in I)
def mul(c,i): c=Q(c); return (c*i[0],c*i[1]) if c>=0 else (c*i[1],c*i[0])
def c(x): return Q(x),Q(x)
sh=lambda i:f"[{float(i[0]):.6f}, {float(i[1]):.6f}]"
rho=Q(253,1000); d0=Q(5,59); eta=Q(1,10**6); x=11; eps=Q(1,10000)
z=[Q(7146,1000),Q(8828,1000),Q(10295,1000),Q(11666,1000)]; Z=lambda j: z[j] if j<4 else Q(13)+Q(135,100)*(j-4)
dl=lambda j:d0/3**j
# 1. stages:  E_j = (1-d)(2 log z + 1 - log(1-eta)) - z + log(1/d) - 2(1-d)log(1-d)
for j in range(5):
    d=dl(j); zz=Z(j)
    E=add(mul(2*(1-d),log(zz)),c(1-d),mul(-(1-d),log(1-eta)),c(-zz),mul(-1,log(d)),mul(-2*(1-d),log(1-d)))
    print("stage",j,"1/delta",float(1/d),"z",float(zz),"k",float(2*zz/d),"E",sh(E)); assert E[1]<=-eps*(j+1)
    k=2*zz/d; kp=2*(1-d)/d
    assert k>kp and (k-kp)/2>=log(2)[1]+log(1/eta)[1]
# tail j>=4: E'_j = 2 log z_j + 1 - log(1-eta) - z_j + log(1/delta_j) >= E_j, and E'_(j+1)-E'_j <= 2*1.35/13+log 3-1.35
Ep=add(mul(2,log(Q(13))),c(1),mul(-1,log(1-eta)),c(-Q(13)),mul(-1,log(dl(4)))); st=2*Q(135,100)/Q(13)+log(3)[1]-Q(135,100)
print("E'_4",sh(Ep),"step",float(st)); assert Ep[1]<=-5*eps and st<=-eps
# 2. nu = sum_j z_j/(delta_j 11^j); tail j>=4 in closed form, q=3/11
q=Q(3,11); tail=q**4*(Q(13)/(1-q)+Q(135,100)*q/(1-q)**2); nu=(sum(z[j]*q**j for j in range(4))+tail)/d0
print("nu",float(nu)); assert Q(125)<nu<Q(126)
# 3. g(rho) = int_rho^1 log(x/h(x)) dx, F(t)=t log t - t
F=lambda t: add(mul(t,log(t)),c(-t))
xs=Q(17,35)
i0=add(F(Q(1)),mul(-1,F(rho)))                                   # int log x
i1=mul(Q(1,2),add(F(Q(1)),mul(-1,F(Q(1,3)))))                      # int_{2/3}^1 log(2x-1)
i2=add(F(Q(1,3)),mul(-1,F(xs-Q(1,3))))                            # int_{17/35}^{2/3} log(x-1/3)
i3=add(mul(Q(1,4),add(F(4*xs-1),mul(-1,F(4*rho-1)))),mul(xs-rho,log(Q(16,99))))   # int_rho^{17/35} log((4x-1)16/99)
assert xs-Q(1,3)==(4*xs-1)*Q(16,99) and 2*Q(2,3)-1==Q(2,3)-Q(1,3)
g=add(i0,mul(-1,i1),mul(-1,i2),mul(-1,i3)); print("g",sh(g))
# 4. the constant
T=add(g,mul(rho,log(nu)),mul(d0*Q(3,2),log(x))); print("log C",sh(T),"log 9",sh(log(9)),"margin",float(log(9)[0]-T[1]))
import math; print("C about",math.exp(float(T[1]))); assert T[1]<log(9)[0]
print("ALL CHECKS PASSED")
