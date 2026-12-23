"""Exact check of part 2 of the certificates for (C_4) with 6 <= n <= 27 (Theorem 5.5). Standard library only.
Usage: python3 check_slopes.py quadruples_6.json slopes_6.json [quadruples_7.json slopes_7.json ...]
It shows phi <= (u)_4 with one number lam (a slope) for each pair (h,k), and prints the number of errors.
For each n, h = 0: phi(0) <= (n)_4. For h >= 1 and each number k of rows with h_i >= 1 (k <= 2h <= k(n-1)) the table must have exactly
one entry [n,h,k,p,q], q > 0, and with lam = p/q, for every x = 1..n-1:  p0(h) + 2h lam + k (g_h(x) - lam x) <= (n-k)_4.
phi is evaluated directly at the vector with one entry x (minus its value at 0), not through a formula for g."""
import json,sys
from fractions import Fraction as F
from math import comb,perm
def bad(D,S):
    d=int(D['denominator']); fam='n0' in D; errs=[]; num=0; T={}
    for e in S['slopes']:
        n,h,k,p,q=e
        if not all(type(z) is int for z in e) or q<=0: errs.append(('entry',e)); continue
        if (n,h,k) in T: errs.append(('double',e))
        T[n,h,k]=F(p,q)
    for n in (range(D['n0'],D['n1']+1) if fam else [D['n']]):
        a=[(q['r'],q['j'],F(sum(int(c)*(n-D['n0'])**i for i,c in enumerate(q['coeff'])) if fam else int(q['coeff']),d)) for q in D['phi']]
        phi=lambda v,h:sum(c*(sum(comb(z,r) for z in v) if r else 1)*h**j for r,j,c in a)
        if phi([],0)>perm(n,4): errs.append(('h=0',n))
        want={(n,h,k) for k in range(1,n+1) for h in range(1,n*(n-1)//2+1) if k<=2*h<=k*(n-1)}; have={t for t in T if t[0]==n}
        errs+=[('missing',t) for t in want-have]+[('extra',t) for t in have-want]
        for h in range(1,n*(n-1)//2+1):
            p0=phi([],h); g=[phi([x],h)-p0 for x in range(n)]
            for k in range(1,n+1):
                l=T.get((n,h,k))
                if l is None or (n,h,k) not in want: continue
                for x in range(1,n):
                    num+=1
                    if p0+2*h*l+k*(g[x]-l*x)>perm(n-k,4): errs.append(('fails',n,h,k,x))
        for t in have: del T[t]
    return errs+[('other n',t) for t in T],num
if __name__=='__main__':
    ok=len(sys.argv)>2
    for c,s in zip(sys.argv[1::2],sys.argv[2::2]):
        D=json.load(open(c)); S=json.load(open(s)); e,num=bad(D,S); ok&=not e
        print(c.split('/')[-1],'entries',len(S['slopes']),'inequalities',num,'errors',len(e),e[:3])
    sys.exit(0 if ok else 1)
