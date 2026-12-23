"""Proof that inequality (2.1) fails for the example in Section 2: p < 0.201 e^(-n) inf G(x)/(x_1...x_n).

n rows with n labels of weight 1/n: one label in each of n-1 cliques and one free label. The rows are divided
into n1 clusters of b1 rows and n2 clusters of b2 rows. Two free labels are in conflict if their rows are in the
same cluster or in clusters of different sizes. Every other conflict is inside a clique.

Upper bound. A choice without conflicts with k free labels uses k clusters of one size and k different rows for
them, and the other n-k rows have different cliques. So p = (n-1)!/n^n * S with
S = sum over the two sizes and k >= 1 of C(n_g,k) b_g^k/(k-1)!. By Robbins n! < sqrt(2 pi n) (n/e)^n e^(1/(12n)).

Lower bound. G(x) = (F1 + F2 - 1) (1 + sum_i x_i/n)^(n-1), where F_g is the product over the clusters C of size
b_g of 1 + sum_(i in C) x_i/n. Hence G >= F1^h F2^(1-h) (1 + sum x_i/n)^(n-1) for 0 <= h <= 1. The weighted
inequality of the means for each factor 1 + ... gives a multiple of x_1...x_n if the weights satisfy the two
equations asserted below.

Weights and S are exact fractions. Logarithms are evaluated with 60 digits. Usage: python3 route_example.py
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("run without -O: the assertions are part of the check")
getcontext().prec = 60
PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459")

n1, b1, n2, b2 = 724, 17, 57, 836
h, al1, al2 = Q(201488, 515713), Q(137257, 786327), Q(477529, 523295)
n = n1 * b1 + n2 * b2
assert n == 59960


def dec(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def log(q):
    return dec(Q(q)).ln()


w1 = (n1 * b1 - h * n1 * al1) / (n - 1)
w2 = (n2 * b2 - (1 - h) * n2 * al2) / (n - 1)
w0 = 1 - w1 - w2
assert 0 < h < 1 and 0 < al1 < 1 and 0 < al2 < 1 and min(w0, w1, w2) > 0
# exponent of x_i for a row in a cluster of the first and of the second size
assert h * al1 / b1 + (n - 1) * w1 / (n1 * b1) == 1
assert (1 - h) * al2 / b2 + (n - 1) * w2 / (n2 * b2) == 1


def cluster(al, b):  # log of the constant in 1 + sum x_i/n >= const * prod x_i^(al/b)
    return -dec(1 - al) * log(1 - al) + dec(al) * (log(Q(b, n)) - log(al))


lower = (dec(h * n1) * cluster(al1, b1) + dec((1 - h) * n2) * cluster(al2, b2)
         + (n - 1) * (-dec(w0) * log(w0)
                      + dec(w1) * (log(Q(n1 * b1, n)) - log(w1))
                      + dec(w2) * (log(Q(n2 * b2, n)) - log(w2))))

S = Q(0)
for m, b in ((n1, b1), (n2, b2)):
    term = Q(m * b)
    S += term
    for k in range(2, m + 1):
        term = term * (m - k + 1) * b / (k * (k - 1))
        S += term
upper = ((2 * PI).ln() - Decimal(n).ln()) / 2 + 1 / Decimal(12 * n) + log(S)

print("log inf G(x)/(x_1...x_n) >=", round(lower, 6))
print("log(p e^n)               <=", round(upper, 6))
assert upper - lower < Decimal("0.201").ln() - Decimal("0.0001")
print("OK: p < 0.201 e^(-n) inf G(x)/(x_1...x_n), n =", n)
