"""Rational proofs of the numerical statements in Sections 3 and 5 to 7 of
paper/partial-transversals.pdf. Every rounding is in the safe direction.
Python 3, standard library only, about two seconds."""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

N = 5000
BETA = F(13, 100)
# First solution of exp(x) = 2 x^2.
X0, X1 = F(148796206, 10**8), F(148796207, 10**8)
SCALE = 10**10
J = 9


def cells(lo, hi):
    for i in range(lo, hi):
        yield F(i, N), F(i+1, N)


def delta(x, j):
    return x**(2*j+1) * (1-x*x) / (1-x**(2*j+2))


def inv_c(x):
    return x/(1+x*x)


def L(x):
    return x/(1-x*x)


def exp_upper(x):
    assert 0 <= x < 2
    return sum(x**j/factorial(j) for j in range(12)) + x**12/factorial(12)/(1-x/13)


def floor(x):
    return (x*SCALE).__floor__()


def ceil(x):
    return -floor(-x)


def late(p, q, b):
    A, B = 1-q, 1-p
    middle = q <= F(569, 1000)
    if middle:
        # b = a varies. Use its lower bound for the cell.
        b, M = A, L(q)
    elif p >= F(6279, 10000):
        # Only the part r <= r_* of this final cell is needed.
        b, M = 1/(2*X1**2), X1
    else:
        z = (1-q)**2/q
        b = min(b, F(38, 100))
        while True:
            M = 1/(z+2*b)
            if b*exp_upper(M) <= 1:
                break
            b -= F(1, 10000)
            assert b >= F(225, 1000)
    assert b <= A
    assert q*M*(B-b+delta(q, 2)) + exp_upper(q*M)*BETA < p-delta(p, 2)
    assert M <= F(149, 100)
    gamma = q*M/(1+q*M)
    assert 2*gamma < 1
    # Base coefficients can have either sign. Drop negative ones from degree three.
    tail = sum(max(0, B*q**i + (B**i if i%2 else -A**i))*M**(i-2)/factorial(i)
               for i in range(3, 12)) + 2*M**10/factorial(12)/(1-M/13)
    if middle:
        assert (B*q*q-A*A)/2 + tail < 0
    # From m=J on, all decreasing finite terms are frozen at J.
    peak = prev = plain = old = 0
    for m in range(2, J+1):
        D, d = delta(q, m-1), delta(q, m)
        U = 1/(1/L(p)+D)
        k = ((B+d)*q*q-A*A)/2
        cov = 0
        if m > 2:
            k += (1+q*q)*D/2
            factor = 1 if m == J else F(m-2, m)
            k += factor*(tail+d*q**3*M/(6*(1-q*M/4)))
            cov = gamma*q*(B-b+D)
        cost = (max(0, k)*M*M+cov*(M-U))/(1+p*U)
        h = B-b+D
        if m < J:
            prev = F(ceil(gamma*min(2*prev, prev+h)+cost), SCALE)
            old = F(ceil(2*gamma*old+cost), SCALE)
            peak = max(peak, prev)
            plain = max(plain, old)
        else:
            fixed = cost/(1-2*gamma)
            peak = max(peak, min(fixed, (cost+gamma*h)/(1-gamma)))
            plain = max(plain, fixed)
    return ceil(peak*M/p), ceil(plain*M/p), b


def check():
    assert sum(X0**j/factorial(j) for j in range(18)) > 2*X0**2
    assert sum(X1**j/factorial(j) for j in range(18)) + 2*X1**18/factorial(18) < 2*X1**2
    assert F("4.53730") < X1**2/(X1-1) < X0**2/(X0-1) < F("4.53731")
    assert F("0.6279")/(1-F("0.6279"))**2 < F("4.53730") < F("4.53731") < F("0.628")/(1-F("0.628"))**2
    assert 2*delta(F("0.628"), 2) < BETA
    assert (1-F(38, 100))**2 >= F(38, 100)
    # Section 3: omega(t_*) = 1/X_* > 0.67, f(3.7) > 1/t_*, and 7.4 exp(-3.7) < 0.19.
    e37 = sum(F(37, 10)**j/factorial(j) for j in range(25))   # below exp(3.7)
    assert 1/X1 > F(67, 100) and F(10, 37)-2/e37 > 1/X1-1/X1**2 and F(74, 10)/e37 < F(19, 100)
    assert (1-F(38, 100))/exp_upper((1-F(225, 1000))*F(149, 100)) > BETA
    early_D = early_split = early_edges = 0
    for p, q in cells(0, N//2):
        A, B = 1-q, 1-p
        d = delta(q, 2)
        K = (A*A-(B+d)*q*q-(1+q*q)*d)/2
        K -= ((B+d)*q**3+B**3)*L(q)/(6*(1-L(q)/4))
        assert K > 0
        U = L(p)/(1+L(p)*delta(q, 1))
        ring = 1/(1+2*d*L(q))
        f = ring/(1+q*q)
        exp = exp_upper(q*L(q))
        # delta_2/r <= q^4 throughout this cell.
        assert (1-q**4)/exp-q**4 > 0
        early_D += floor(f*p*((1-q**4)/exp-q**4))
        P = K*inv_c(p)*U/exp
        charge = min(A/(1+L(q)/A)**2, 1/((2+L(q))*(1+L(q))))
        E = A*inv_c(p)**2*charge
        better = ring/((1-p*p)*(1+2*(d+P+E)*L(q)))
        early_split += floor(better*P)
        early_edges += floor(better*E)
    units = SCALE*N
    print("scale", units, "D", early_D, "split", early_split, "edges", early_edges)
    assert 100*early_D >= 9*units
    loss = plain = 0
    b = F(38, 100)
    # Finer cells where the bound b changes quickly.
    for i in range(5000, 6280):
        p, q = F(i, 10000), F(i+1, 10000)
        add, simple, b = late(p, q, b)
        plain += (simple+1)//2
        loss += (add+1)//2
        if q in (F(569, 1000), F(619, 1000), F(5, 8), F(628, 1000)):
            print("through", q, "plain", plain, "loss", loss, "net S", early_split+early_edges-loss)
            if q == F(619, 1000):
                assert q/(1-q)**2 > F(17, 4)
                assert 1000*(early_split+early_edges-plain) > 6*units
    # Beyond the jump: bound (16).
    p, q = F(".627974"), F(".628061")
    assert p/(1-p)**2 < F("4.53730") and q/(1-q)**2 > F("4.54")
    z = (1-q)**2/q
    gamma = q/(1+z)
    V = (gamma*q+(1-p+delta(p, 2))/z)/(1-gamma)
    extra = (q-p)*V/(p*z)
    print("extra loss bounded by", ceil(extra), "/", SCALE)
    net_D = F(early_D-2*loss, units)-2*extra
    net_S = F(early_split+early_edges-loss, units)-extra
    print("net D and S at 4.54, units of 1e-10", floor(net_D), floor(net_S))
    assert net_D > F(".07") and net_S > F(".001")


if __name__ == "__main__":
    check()
