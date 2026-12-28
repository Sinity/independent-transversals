"""Cross-check of two numbers in paper/helper-bounds.tex, second edition. Standard library only.

1. The constant C of (1), from the levels in lean-helper-bounds/Integral/Table.lean.
2. The exponent E of Section 3 at every deadline.

Decimal arithmetic with 40 digits. This is a check of the arithmetic and no part of the proof:
Lean proves both facts (Integral.cert_main and Helpers.rateOf_le).

    python3 -IB constant.py [path to Table.lean]
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from pathlib import Path
import re
import sys

getcontext().prec = 40


def dec(q):
    return D(q.numerator) / D(q.denominator)


def log(q):
    return dec(q).ln()


here = Path(__file__).resolve().parent
table = Path(sys.argv[1]) if len(sys.argv) > 1 else (
    here / "../../lean-helper-bounds/Integral/Table.lean")
grid = [(F(int(a), 10000), F(int(b), 100000))
        for a, b in re.findall(r"^\s*\((\d+), (\d+), \[", table.read_text(), re.M)]
assert len(grid) == 42 and grid[-1][0] == F(14, 5)
assert all(x[0] < y[0] for x, y in zip(grid, grid[1:]))

Z = F(2199223, 33500)
a = 1 / (4 * Z - 10)


def primitive(terms, t):
    """Of g(t)/t for g = sum c/(u+v t): sum (c/u) log(t/(u+v t))."""
    return sum(dec(c / u) * log(t / (u + v * t)) for c, u, v in terms)


pieces, start = [], a
for end, terms in [(F(299, 5000), [(F(4), F(5), F(10))])] + [
        (e, [(l / 2, F(1), F(1)), (1 - l / 2, F(2), F(1))]) for e, l in grid]:
    pieces.append((start, end, terms))
    start = end
integral = sum(primitive(q, e) - primitive(q, s) for s, e, q in pieces)
# (1+1/(1+3t))/(2+t) = (3/5)/(1+3t) + (4/5)/(2+t), and log(t/(u+v t)) tends to -log v
last = [(F(3, 5), F(1), F(3)), (F(4, 5), F(2), F(1))]
integral += sum(dec(c / u) * -log(v) for c, u, v in last) - primitive(last, start)
C = (18 * log(F(101, 100)) + log(Z + 1 / a) - integral).exp()
print("C =", +C.quantize(D("1e-10")))
assert C < D("4.71")

# The start: Z bounds d times the mean score.
x0, w = F(9, 100), F(10201, 10000)
nu0 = F(2477, 1000) * F(101, 100) / x0 + F(10201, 8040)
assert F(2477, 1000) / x0 + F(906, 100) + nu0 == Z

# The exponent at the deadlines j < 3000. The coefficient of x is negative, so it stays below its
# limit -0.0004... for later j.
worst = None
for j in range(3000):
    x = D("0.09") / D("1.01") ** j
    K = D("2.477") / x + D("9.06") + D(j) / 40
    nu = D("2.477") * D("1.01") / x + D(10201) / D(8040)
    e = D("0.4") * x
    ratio = (2 * nu / (D("6.25") * x)).ln()
    assert ratio <= D("0.8") * K
    E = (D("7.25").ln() + x + 200 * x * D("1.01").ln() + x * (ratio - D("0.8") * (1 + e) * K)
         + K * e * e + (e + e * K) / 8000)
    worst = E if worst is None else max(worst, E)
print("largest E =", +worst.quantize(D("1e-8")))
assert worst < D(-1) / 4000
print("passed")
