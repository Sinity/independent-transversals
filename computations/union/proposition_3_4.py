"""Checks Proposition 3.4 of the paper: for n >= 10 the inequality
  p >= n!/n^n + kappa E[1(x ~ y, x' ~ y) (1 - m(N(x) u N(y)))],   kappa = n^3 (1/2 + ... + 1/n) n!/n^n,
is false for some weighted conflict graph on n rows. x, x' are labels of one row, y is a label of another, and the order of the rows is random.
In all examples the labels fall into classes, and two labels of different rows are in conflict exactly if they are in the same class.
An example is given by the matrix of the weights of the classes (columns) in the rows. The proposition is also proved in Lean, for all n >= 10;
here the examples are computed for n <= 16. Exact arithmetic, standard library only.
Usage: python3 proposition_3_4.py
"""
from fractions import Fraction as F
from math import factorial

def no_conflict(A):
    """the probability that labels chosen from all rows are in different classes"""
    states = {0: F(1)}                                    # set of the classes used so far
    for row in A:
        new = {}
        for used, p in states.items():
            for c, a in enumerate(row):
                if a and not used >> c & 1: new[used | 1 << c] = new.get(used | 1 << c, 0)+p*a
        states = new
    return sum(states.values())

def sides(A):
    """p and the expectation, divided by n!/n^n and 1, and kappa divided by n!/n^n"""
    n = len(A); assert all(sum(row) == 1 for row in A)
    E = sum((1-sum(row[c] for row in A))*A[i][c]**2*A[j][c] for c in range(len(A[0])) for i in range(n) for j in range(n) if i != j)/(n*(n-1))
    return no_conflict(A)*n**n/factorial(n), E, n**3*sum(F(1, i) for i in range(2, n+1))

def example(n):
    zero = F(0)
    if n < 13:                                            # nine classes that meet all rows, and e = n-9 more
        e = n-9; a, b = F(9, 40), F(31, 360)
        return [[a if c == k else zero for c in range(e)]+[b]*9 for k in range(e) for _ in range(4)]+[[zero]*e+[F(1, 9)]*9]*(9-3*e)
    m = n-13                                              # rows with a single label
    return ([[F(1, 8)]*8+[zero]*(6+m)]*9+[[zero]*(8+3*q)+[F(1, 3)]*3+[zero]*(3-3*q+m) for q in range(2) for _ in range(2)]
            +[[zero]*(14+k)+[F(1)]+[zero]*(m-1-k) for k in range(m)])

for n in range(10, 17):
    p, E, kappa = sides(example(n)); gap = p-1-kappa*E; assert gap < 0 and (n < 13 or p == 0) and (n < 13 or E > 0)
    print(f'n = {n}: (p - right side) n^n/n! = {float(gap):.4f}'+(f' = {gap}' if n < 13 else ''))
print('all inequalities are false')
