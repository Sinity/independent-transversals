"""Exact certificate for the two-variable bound in Section 4 of Forest projection laws. Standard library only."""
from fractions import Fraction as Q
from math import comb, lcm
from collections import Counter


def values(p, t, branch):
    c = p / 2
    H = (2 - 3*c)*t
    D = 2 - c
    A = H + c if branch == 0 else Q(6,5)
    N = 45*D
    R = 45*D + 15*c*D + 15*H - 5*A*c*(1-c)
    gap = D*(2+H)*N - (4+H)*R
    # Positive denominators N*(4+H)*(2+H) and 2*N*R*(4+H).
    return (gap*(2+H) + 2*c*(4+H)*N,
            2*gap*R + 5*c*(4+H)*N*R - 4*c*(4+H)*N*N)


def bernstein_row(v):
    """Polynomial given at i/n. Forward differences give Newton coefficients."""
    n = len(v)-1
    powers = [Q(0)]*(n+1)
    basis = [Q(1)]
    for i in range(n+1):
        for j,x in enumerate(basis):
            powers[j] += v[0]*x
        v = [b-a for a,b in zip(v,v[1:])]
        basis = [(n*a-i*b)/(i+1) for a,b in zip([Q(0)]+basis,basis+[Q(0)])]
    return [sum(powers[k]*comb(i,k)/comb(n,k) for k in range(i+1))
            for i in range(n+1)]


def transpose(M):
    return [list(z) for z in zip(*M)]


def coefficients(branch, index):
    # Degree <= (7,3) in p,t, see direct formulas in values().
    M = [[values(Q(i,7),Q(j,3),branch)[index] for j in range(4)] for i in range(8)]
    for _ in range(2):
        M = transpose([bernstein_row(v) for v in M])
    den = lcm(*(x.denominator for row in M for x in row))
    return [[int(den*x) for x in row] for row in M]


def halves(M):
    """Bisect last variable. Multiply all child coefficients by 2^degree."""
    left, right = [], []
    for row in M:
        a,b = [],[]
        while row:
            a.append(row[0] << (len(row)-1))
            b.append(row[-1] << (len(row)-1))
            row = [x+y for x,y in zip(row,row[1:])]
        left.append(a)
        right.append(b[::-1])
    return transpose(left),transpose(right)


def certify(branch):
    stats = Counter()
    stack = [(coefficients(branch,0), coefficients(branch,1), '')]
    while stack:
        P,Q2,path = stack.pop()
        if min(map(min,P)) >= 0:
            i=0
        elif min(map(min,Q2)) >= 0:
            i=1
        else:
            if len(path)>=52 or max(map(max,P))<0 and max(map(max,Q2))<0:
                raise ArithmeticError((branch,path))
            for k,(A,B) in enumerate(zip(halves(P),halves(Q2))):
                stack.append((A,B,path+str(k)))
            continue
        stats[i]+=1
        stats['depth']=max(stats['depth'],len(path))
    print('branch',branch,'leaves by bound',stats[0],stats[1],'max bisections',stats['depth'])


if __name__ == '__main__':
    for branch in [0,1]:
        certify(branch)
