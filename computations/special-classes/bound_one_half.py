"""Appendix B of "When are there at least 2d^n independent transversals?": the bound 1/2 is sharp, exact.

A path of 2L+1 rows. In the rows of the two arms a class of probability a (load bound) is completely joined to a class
of probability 1-a of the next row towards the middle; the middle row has two classes of probability 1/2.
Prints the quotient P / prod(1 - beta_i). Usage: python3 bound_one_half.py
"""
from fractions import Fraction as F


def quotient(a, L):
    """Arm rows 1 (end), ..., L. Up class: probability a; class towards the row below: 1-a, or 1/2 in the middle."""
    clear, up = F(1), a                 # no conflict in the arm, and the part of it with the label in the up class
    free = F(1)                         # product of the 1 - beta over the arm
    for row in range(1, L + 1):
        if row > 1:
            clear, up = clear - (1 - a) * up, a * clear
        below = (1 - a) * a if row > 1 else 0
        above = a * (1 - a) if row < L else a / 2
        free *= 1 - below - above
    # the middle label is in one of two classes of probability 1/2, each blocked by one arm
    p = 2 * F(1, 2) * (clear - up) * clear
    return p / (free ** 2 * (1 - a))


if __name__ == "__main__":
    for a, L in ((F(1, 2), 20), (F(3, 5), 20), (F(11, 20), 150)):
        print("load", a, " rows", 2 * L + 1, " quotient", float(quotient(a, L)))
