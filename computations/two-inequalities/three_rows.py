"""The inequality (6.7) for three rows (Section 7), in exact fractions.

Use: python3 three_rows.py       (standard library only)

With mu in place of Z, times Z_1 Z_2 Z_3, the left side of (6.7) is a polynomial N in z_1, z_2, z_3
and the three link masses. The program puts z_2 = z_1 + x, z_3 = z_1 + x + y, and writes the unused
masses f_r = 2 - (link masses at row r) in barycentric coordinates l_0, ..., l_3 of each of the
three simplices in the paper, homogeneous in l. If all coefficients of N in z_1, x, y, l_0, ..., l_3
are positive, N >= 0 there. second_check.py does the same with other code.
"""
from fractions import Fraction as Q
from functools import reduce

VARIABLES = 7  # z_1, x, y, l_0, l_1, l_2, l_3


def combine(*terms):
    """The sum of c * p over the pairs (c, p); a polynomial is a dictionary {exponents: c}."""
    result = {}
    for c, p in terms:
        for k, v in p.items():
            result[k] = result.get(k, 0) + c * v
    return {k: v for k, v in result.items() if v}


def times(*factors):
    def two(p, q):
        result = {}
        for i, a in p.items():
            for j, b in q.items():
                k = tuple(s + t for s, t in zip(i, j))
                result[k] = result.get(k, 0) + a * b
        return result
    return reduce(two, factors)


def variable(i):
    return {tuple(int(i == j) for j in range(VARIABLES)): Q(1)}


ONE = {(0,) * VARIABLES: Q(1)}
Z1, X, Y = variable(0), variable(1), variable(2)
L = [variable(3 + i) for i in range(4)]
TOTAL = combine(*[(1, l) for l in L])  # equal to 1; it makes everything homogeneous


def numerator(vertices):
    f = [combine(*[(v[i], l) for v, l in zip(vertices, L)]) for i in range(3)]
    half = Q(1, 2)
    # e[i] is the link mass of the two rows other than i: 2 e[i] = 2 + f_i - f_j - f_k
    e = [combine((1, TOTAL), (half, f[i]), *[(-half, f[j]) for j in range(3) if j != i])
         for i in range(3)]
    z = [Z1, combine((1, Z1), (1, X)), combine((1, Z1), (1, X), (1, Y))]
    u = [combine((2, ONE), (1, t)) for t in z]
    mu = combine((1, times(*u, TOTAL)), *[(-1, times(u[i], e[i])) for i in range(3)])
    parts = [combine((1, times(u[i - 1], u[i - 2], TOTAL)), (-1, e[i])) for i in range(3)]
    result = {}
    for i in range(3):
        square = combine((1, times(z[i], z[i])), (4, z[i]))
        bracket = combine((1, times(mu, mu)), (-1, times(square, parts[i], parts[i])),
                          (-4, times(TOTAL, TOTAL)))
        result = combine((1, result), (1, times(bracket, parts[i - 1], parts[i - 2])))
    return result


if __name__ == '__main__':
    o, e = (0, 0, 0), (2, 2, 2)
    p = [(2, 0, 0), (0, 2, 0), (0, 0, 2)]
    for pair in ((p[0], p[1]), (p[0], p[2]), (p[1], p[2])):
        coefficients = numerator((o, e, *pair)).values()
        assert min(coefficients) > 0
        print('vertices', o, e, *pair, ':', len(coefficients), 'coefficients, the least is',
              min(coefficients))
    print('all coefficients are positive')
