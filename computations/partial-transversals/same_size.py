"""Section 8 of paper/partial-transversals.pdf: every row, up to tau (standard library only).
The first part proves the numerical statements with rational numbers. The second part compares
rows of small systems with the ring by complete enumeration; it is evidence only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")


def delta(r, m):
    return r**(2*m+1)/sum(r**(2*k) for k in range(m+1))


def ell(r):
    return r/(1-r*r)


def neglog(a, terms=60):
    """Lower and upper bound of -log(1-r), a = 1-r."""
    r = 1-a
    s = sum(r**k/k for k in range(1, terms))
    return s, s+r**terms/(terms*(1-r))


def general():
    # r(tau) lies between these numbers: L + log(1-r) changes sign there.
    assert ell(F('.5693')) < neglog(1-F('.5693'))[0]
    assert ell(F('.5694')) > neglog(1-F('.5694'))[1]
    # Nonnegative coefficients from degree three on for r >= 0.55.
    assert F('.55')**4 >= F('.45')**3
    # Everything below is monotone in r, so r = 0.57 is enough.
    r = F('.57'); a = 1-r; L = ell(r); B = a*(a-r*r)/2
    assert B > 0 and r*L < 3
    assert a >= 2*(1+r*r)*r**4 and 1-r*r >= a/(1+r*r)       # a R_{m-1} >= 2 delta_{m-1}; one row
    extra = r*r/(2*(1-r*L/3))
    assert delta(r, 2)*extra < B                            # two rows
    assert (1+r*r)*delta(r, 3)/2 + delta(r, 4)*extra < B/2  # four rows
    assert r*r < F(4, 5)                                    # and more
    assert 1-2*r+r**3 > 0 and 27*(F(1, 2)-F(577, 1000)+F(577, 1000)**3) > 0


def three_rows():
    lo, hi = F('.56'), F('.5694')
    z = hi+1/hi-2
    assert z > F('.32') > 3*hi**3/2 and F('.32')+F(1, 4) > 2*hi**3
    k, w = F('.245'), F('1.7')
    assert hi**2/(1+hi**2) < k and 9*(1-k) > 3*k+w
    # r(1-r)/(1+r^2) is below .21 everywhere, and below .188 from .56 on.
    assert 4*F('.21')*F('1.21') > 1
    assert 1-2*lo-lo**2 < 0 and lo*(1-lo)/(1+lo**2) < F('.188')
    for r, slope, const, th, bound in ((lo, F(0), F('1.1'), F(0), F('.21')),
                                       (hi, F('.096'), F('1.013'), F('.069'), F('.188'))):
        a, c, d3 = 1-r, r+1/r, delta(r, 3)
        s = (a+d3)*r**2/a**2
        assert s < 1 and (k*s+bound)/(1-s) < w
        assert lo**4/(1+lo**2+lo**4) > th
        M = lambda p: const-slope*p
        for p in (0, 1):
            assert c*(a*a-(a+d3*p)*r*r)/r**4 > M(p)
        for x in (0, F(1, 9)):                              # no beta_i equal to u_i
            assert 1-2*th-(2-3*th)*x < M(1)*(1-(w+3*k)*x)
        for d in (0, 1):                                    # one
            assert M(d)-1+th+th*d >= F('.055')
        gap = lambda d: (1-k)*M(d)-((2*k+w)*M(d)-1+th*d)*d-F('.692')+F('1.29')*d
        # gap is a quadratic; its three Bernstein coefficients are nonnegative.
        assert min(gap(0), gap(1), 2*gap(F(1, 2))-(gap(0)+gap(1))/2) >= 0
        assert (F('.692')+F('1.29')-F('.22'))**2 < 4*F('.692')*F('1.29')
        assert M(F(1, 4)) > 1-th                            # two
        assert M(F(1, 4))*(4*(1-k)-k-w) > th/4
        assert M(1)*(9*(1-k)-w) > 1                         # three


def ring_row(r, n):
    """Probability that a row of the ring with n rows is not used."""
    s = (1+r)/(1-r)
    return (1-r**(2*n))/(1+r**(2*n))/s


def weights(n, k, adj, t):
    """Total weight, and for each row the weight of the choices that do not use it."""
    tot, un = F(0), [F(0)]*n
    def go(i, chosen, w, free):
        nonlocal tot
        if i == n:
            tot += w
            for x in free:
                un[x] += w
            return
        go(i+1, chosen, w, free+[i])
        for x in range(2*k):
            if not any((i, x) in adj[v] for v in chosen):
                go(i+1, chosen+[(i, x)], w*t/k, free)
    go(0, [], F(1), [])
    return tot, un


def tests():
    rng = Random(27); count = rings = 0
    for n, k, reps in ((2, 1, 10), (3, 1, 40), (4, 1, 40), (5, 1, 40), (6, 1, 20),
                       (2, 2, 20), (3, 2, 50), (4, 2, 25), (3, 3, 10)):
        for _ in range(reps):
            V = list(product(range(n), range(2*k))); adj = {v: set() for v in V}
            def join(u, v):
                adj[u].add(v); adj[v].add(u)
            keep = rng.choice((F(7, 10), F(9, 10), 1))
            if n > 2 and rng.random() < .5:
                for i in range(n):
                    for x in range(k):
                        for y in range(k, 2*k):
                            if rng.random() < keep:
                                join((i, y), ((i+1) % n, x))
            P = [e for e in combinations(V, 2) if e[0][0] != e[1][0]]; rng.shuffle(P)
            for u, v in P:
                if v not in adj[u] and max(len(adj[u]), len(adj[v])) < k and rng.random() < keep:
                    join(u, v)
            single = all(len({v[0] for v in adj[u]}) == 1 and len(adj[u]) == k for u in V)
            linked = {i: {v[0] for x in range(2*k) for v in adj[i, x]} for i in range(n)}
            seen, todo = {0}, [0]
            while todo:
                for i in linked[todo.pop()]-seen:
                    seen.add(i); todo.append(i)
            ring = single and len(seen) == n and (n == 2 or all(len(x) == 2 for x in linked.values()))
            rings += ring
            for r in (F(1, 10), F(1, 2), F('.5693')):
                tot, un = weights(n, k, adj, r/(1-r)**2)
                for i in range(n):
                    bound = ring_row(r, n)*tot
                    assert un[i] == bound if ring else un[i] < bound or (n == 2 and un[i] == bound)
                    count += 1
    print(count, 'rows compared with the ring of the same size;', rings, 'systems were rings')


def three_row_test():
    """The polynomial inequality of the three-row step at random points and at all vertices."""
    rng = Random(8); count = 0
    for _ in range(400):
        x = sorted(rng.sample(range(1, 21), 3)); u = [F(x[0], 20), F(x[1]-x[0], 20), F(x[2]-x[1], 20)]
        for b in list(product(*((v, F(1)) for v in u)))+[[F(rng.randrange(21), 20) for _ in u]]:
            P = prod(b); al = [p-q for p, q in zip(b, u)]
            for th, M in ((F(0), F('1.1')), (F('.069'), F('1.013')-F('.096')*P)):
                Y = T = 0
                for i in range(3):
                    k, l = (i+1) % 3, (i+2) % 3
                    Y += u[i]*(P*(1-th+th*al[k]*al[l])-(1+al[i])*max(0, al[k])*max(0, al[l]))
                    T += (F('.755')+F('.245')*al[i])*u[k]*u[l]
                assert Y < M*(T-F('1.7')*prod(u)); count += 1
    print(count, 'points of the three-row inequality')


general(); three_rows(); print('numerical statements of Section 8 proved')
tests(); three_row_test()
