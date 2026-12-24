"""The same result as three_rows.py, with other code: polynomials are not built up in the barycentric
coordinates, but expanded first and then substituted. It also compares the polynomial with its
definition at 300 rational points.

Use: python3 second_check.py       (standard library only)
"""
import random
from fractions import Fraction as Q


class Polynomial:
    """A dictionary {exponents: coefficient}."""

    def __init__(self, terms):
        self.terms = {k: v for k, v in terms.items() if v}

    def __add__(self, other):
        if not isinstance(other, Polynomial):
            other = Polynomial({(0,) * len(next(iter(self.terms))): Q(other)})
        result = dict(self.terms)
        for k, v in other.terms.items():
            result[k] = result.get(k, 0) + v
        return Polynomial(result)

    def __mul__(self, other):
        if not isinstance(other, Polynomial):
            return Polynomial({k: v * other for k, v in self.terms.items()})
        result = {}
        for i, a in self.terms.items():
            for j, b in other.terms.items():
                k = tuple(s + t for s, t in zip(i, j))
                result[k] = result.get(k, 0) + a * b
        return Polynomial(result)

    __radd__, __rmul__ = __add__, __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __call__(self, *point):
        total = 0
        for k, v in self.terms.items():
            for x, e in zip(point, k):
                v = v * x ** e
            total += v
        return total


def variables(count):
    return [Polynomial({tuple(int(i == j) for j in range(count)): Q(1)}) for i in range(count)]


def data(z1, x, y, f1, f2, f3):
    """z_i, mu and the three counts mu^(i), from the unused masses f_i of the rows."""
    z = [z1, z1 + x, z1 + x + y]
    u = [2 + t for t in z]
    half = Q(1, 2)
    e = [half * (2 + f1 - f2 - f3), half * (2 + f2 - f1 - f3), half * (2 + f3 - f1 - f2)]
    mu = u[0] * u[1] * u[2] - u[0] * e[0] - u[1] * e[1] - u[2] * e[2]
    return z, mu, [u[1] * u[2] - e[0], u[0] * u[2] - e[1], u[0] * u[1] - e[2]]


def expanded():
    z, mu, a = data(*variables(6))
    return sum((mu * mu - (z[i] * z[i] + 4 * z[i]) * a[i] * a[i] - 4) * a[i - 1] * a[i - 2]
               for i in range(3))


def on_simplex(polynomial, vertices):
    """Puts (f_1, f_2, f_3) = sum of l_j times vertex j and makes the result homogeneous in l."""
    v = variables(7)
    total = v[3] + v[4] + v[5] + v[6]
    f = [sum(l * w[i] for l, w in zip(v[3:], vertices) if w[i]) for i in range(3)]
    degree = max(sum(k[3:]) for k in polynomial.terms)

    def powers(p):
        result = [Polynomial({(0,) * 7: Q(1)})]
        for _ in range(degree):
            result.append(result[-1] * p)
        return result

    f, total = [powers(p) for p in f], powers(total)
    groups = {}
    for k, c in polynomial.terms.items():
        groups.setdefault(k[3:], {})[k[:3] + (0,) * 4] = c
    return sum(Polynomial(c) * f[0][k[0]] * f[1][k[1]] * f[2][k[2]] * total[degree - sum(k)]
               for k, c in groups.items())


if __name__ == '__main__':
    polynomial, rng = expanded(), random.Random(1)
    for _ in range(300):
        point = [Q(rng.randint(0, 40), 8) for _ in range(3)] + [
            Q(rng.randint(0, 16), 8) for _ in range(3)]
        z, mu, a = data(*point)
        value = sum((mu ** 2 - (z[i] ** 2 + 4 * z[i]) * a[i] ** 2 - 4) / a[i] for i in range(3)
                    ) if all(a) else None
        assert value is None or polynomial(*point) == value * a[0] * a[1] * a[2]
    print(len(polynomial.terms), 'terms; agrees with the definition at 300 points')
    p = [(2, 0, 0), (0, 2, 0), (0, 0, 2)]
    for pair in ((p[0], p[1]), (p[0], p[2]), (p[1], p[2])):
        vertices = ((0, 0, 0), (2, 2, 2), *pair)
        coefficients = on_simplex(polynomial, vertices).terms.values()
        assert min(coefficients) > 0
        print('vertices', *vertices, ':', len(coefficients), 'coefficients, the least is',
              min(coefficients))
    print('all coefficients are positive')
