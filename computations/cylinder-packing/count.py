"""Independent maximal-graph count by pairing labelled stubs."""
from functools import cache
from itertools import product
from math import comb, prod

@cache
def pairings(rows):
    # Perfect matchings avoiding two stubs in the same row.
    if not sum(rows):
        return 1
    r = list(rows)
    r[-1] -= 1
    ways = 0
    for i, count in enumerate(r[:-1]):
        if count:
            r[i] -= 1
            ways += count * pairings(tuple(sorted(r)))
            r[i] += 1
    return ways

def simple(rows):
    # rows hold counts of degree-one and degree-two vertices.
    twos = sum(b for a,b in rows)
    total = 0
    for m in product(*(range(b+1) for a,b in rows)):
        if sum(m)%2:
            continue
        stubs = tuple(sorted(a+2*(b-k) for (a,b),k in zip(rows,m)))
        ways = prod(comb(b,k) for (a,b),k in zip(rows,m))
        total += ways * pairings(tuple(sorted(m))) * (-2)**(sum(m)//2) * pairings(stubs)
    answer, rem = divmod(total, 2**twos)
    assert rem==0 and answer>=0
    return answer

def maximal(n):
    value = simple([(0,4)]*n)
    for z in range(5):
        for a in range(5-z):
            if a+z:
                value += n*comb(4,z)*comb(4-z,a)*simple([(a,4-z-a)]+[(0,4)]*(n-1))
    if n>=2:
        value += comb(n,2)*16*simple([(0,3)]*2+[(0,4)]*(n-2))
    return value

if __name__ == '__main__':
    print([maximal(n) for n in range(1,5)])
