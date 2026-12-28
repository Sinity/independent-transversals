"""Numbers used in the proof of Theorem 2.1.  Standard library only.   python3 -I limits.py
1. exact: the constants of the limit process stay below what a flat law may have, for all sizes m (rational bounds for ln 2)
2. exact: systems whose labels form cliques, one label in each of d+1 rows, have no flat law for small d
3. the recursion of Proposition 2.7 with explicit eps, to see the rate of convergence (floating point)"""
from fractions import Fraction as Q
from math import comb,exp,log,perm
def one():
    n=60;lo=sum(Q(1,k*2**k) for k in range(1,n));hi=lo+Q(1,n*2**(n-1))                              # ln 2 = sum 1/(k 2^k)
    assert (2*(1-lo))**2<Q(1,2) and hi**2<Q(1,2)                                                   # mu_2 = 2(1-ln 2) < 2^(-1/2) and ln 2 < 2^(-1/2)
    K=Q(139,100);assert 2*hi<K and all(K**(2*m)<=2**(m-1) for m in range(21,200)) and K*K<2           # from m = 21 on K^m <= 2^((m-1)/2)
    w=Q(1,10**4);c=Q(10003,10000)                                                                  # errors: mu_m+w, and a factor c for every row
    for m in range(2,21): assert ((2*(1-lo)*hi**(m-2)+w)*c**m)**2<Q(1,2**(m-1)),m
    assert c*(2*hi+w)<K
    print('1. mu_m = 2(1-ln 2)(ln 2)^(m-2) at most, and (mu_m+1e-4)*1.0003^m < 2^(-(m-1)/2) for m=2..20; 1.39^m <= 2^((m-1)/2) from m=21 on')
def two():
    bad=[]
    for d in range(1,400):
        worst=[m for m in range(1,d+2) if Q((2*d)**m,perm(2*d,m))**2>2**(m-1)]                       # some word has at least the average probability
        if worst: bad.append((d,len(worst)))
    print('2. cliques: no flat law for d =',[b[0] for b in bad],'; d+1 rows have only',[perm(2*d,d+1) for d in (1,2,3)],'transversals for d=1,2,3')
def three():
    mu=lambda m:m*sum(log(2/(1+(i+.5)/4000))**(m-1) for i in range(4000))/4000
    for eps in (1e-2,1e-3,1e-4):
        T=int(log(1/eps)/eps)+1;L=[2.];D=[1.]                                                        # in units of D, with the error terms of the proof
        for i in range(T): L.append(L[-1]-eps*D[-1]-32*eps**2);D.append((1-eps)*D[-1]+32*eps**2)
        eta=D[-1]/L[-1]
        if L[-1]<.5: print(f'3. eps={eps:g}: lists too short');continue
        q=exp(5*eps**2);k=exp(4*eta)/L[-1];K=[1]+[(exp(4*eta)/L[-1])**m for m in range(1,9)]
        for i in range(T-1,-1,-1):
            k=q*(eps/L[i]+(1-eps)*k);x=eps*D[i]/L[i];N=[1]
            for m in range(1,9):
                v=(1-m*eps-x+9*m*m*eps**2)*K[m]+sum(comb(m,l)*(eps/L[i])**l*q**m*K[m-l] for l in range(1,m+1));N.append(min(v,k**m))
            K=N
        print(f'3. eps={eps:g}: rounds {T}, eta={eta:.3g}, all sizes: {2*k:.5f} per row (limit {2*log(2):.5f}, allowed {2**.5:.5f}); size m times 2^m:',[(m,round(K[m]*2**m,4),round(2**(m-1)*mu(m),4),round(2**((m-1)/2),4)) for m in (1,2,3,4,8)])
one();two();three()
