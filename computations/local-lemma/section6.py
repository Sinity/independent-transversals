"""Numbers in Sections 2 and 6 of "Avoiding conflicts up to load one half". Standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from math import exp, log
def c(k): return (k-1)**(k-1)/(k*(k-2))**((k-2)/2)
def alpha(k):
    b = 2/(1+(1-4/k)**.5); return k*exp((b-1)/2)/b
print("k, c_k, alpha_k:", [(k, round(c(k), 4), round(alpha(k), 4)) for k in (4, 5, 10)], " c_3 =", c(3))
def choices(n, E, k):
    """k^n * sum over matchings of (-1/k^2)^size = choices of an edge at each vertex, none taken from both ends"""
    @lru_cache(None)
    def Z(S):
        if not S: return F(1)
        i = min(S); T = S-{i}; r = Z(T)
        for a, b in E:
            if i in (a, b) and a+b-i in T: r -= F(1, k*k)*Z(T-{a+b-i})
        return r
    return Z(frozenset(range(n)))*k**n
G = {"K4": (4, [(a, b) for a in range(4) for b in range(a)]),
     "K33": (6, [(a, b) for a in range(3) for b in range(3, 6)]),
     "prism": (6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]),
     "Petersen": (10, [(i, (i+1) % 5) for i in range(5)]+[(i, i+5) for i in range(5)]+[(5+i, 5+(i+2) % 5) for i in range(5)])}
for name, (n, E) in G.items(): print(name, choices(n, E, 3), round((4/3**.5)**n, 1))
n, k = 1000, 4; a = 1/(k*(n-1)); r = 1.0; s = 0.0        # Z_m = Z_(m-1) - (m-1) a Z_(m-2), r = Z_m/Z_(m-1)
for m in range(2, n+1): r = 1-(m-1)*a/r; s += log(r)
print("complete graph of 1000 rows, k = 4, base (floating point):", round(k*exp(s/n), 4))
