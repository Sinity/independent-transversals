"""Tests of the proof of Theorem 3.5: (3.5) to (3.9) and the identities in the proof of (3.8), with exact fractions,
on random weighted systems, and the formulas in one variable for n < 400. Usage: python3 theorem_3_5.py"""
import random
from fractions import Fraction as Q
from itertools import permutations, product
def system(n,rng,kind):
    if kind=='classes':
        k=n; W=[[Q(1,n)]*n for _ in range(n)]; lab=[(i,a) for i in range(n) for a in range(n)]
        w={(i,a):W[i][a] for i,a in lab}; adj={p:{q for q in lab if q[0]!=p[0] and q[1]==p[1]} for p in lab}; return n,lab,w,adj
    L=rng.choice([2,3]); lab=[(i,a) for i in range(n) for a in range(L)]; w={}
    for i in range(n):
        v=[rng.randint(1,5) for _ in range(L)]; s=sum(v)
        for a in range(L): w[i,a]=Q(v[a],s)
    pr=rng.choice([.1,.2,.4,.6]); adj={p:set() for p in lab}
    for p in lab:
        for q in lab:
            if p<q and p[0]!=q[0] and rng.random()<pr: adj[p].add(q); adj[q].add(p)
    return n,lab,w,adj
def run(sys):
    n,lab,w,adj=sys
    m={(x,i):sum(w[y] for y in adj[x] if y[0]==i) for x in lab for i in range(n)}
    d={x:sum(w[y] for y in adj[x]) for x in lab}
    e2={x:sum(m[x,i]**2 for i in range(n)) for x in lab}
    av=lambda f:sum(w[x]*f(x) for x in lab)
    co=[(x,y) for x in lab for y in adj[x]]
    cs=lambda f:sum(w[x]*w[y]*f(x,y) for x,y in co)
    g={(x,y,i):sum(w[z] for z in adj[x]&adj[y] if z[0]==i) for x,y in co for i in range(n)}
    gg={(x,y):sum(g[x,y,i] for i in range(n)) for x,y in co}
    s={(x,y):1-sum(w[z] for z in adj[x]|adj[y]) for x,y in co}
    h={(y,x):sum(w[z] for z in adj[y] if z[0]!=x[0] and z not in adj[x]) for x,y in co} # h(y|x)
    for x,y in co: assert d[x]+m[y,x[0]]+h[y,x]+s[x,y]==1
    t=av(lambda x:d[x]); I2=av(lambda x:d[x]**2); I3=av(lambda x:d[x]**3); J=av(lambda x:e2[x]); B=av(lambda x:d[x]*e2[x])
    U=cs(lambda x,y:s[x,y]); P=cs(lambda x,y:h[y,x]); assert t==I2+J+P+U
    U_D=cs(lambda x,y:d[x]*s[x,y]); P1=cs(lambda x,y:d[x]*h[y,x]); M=cs(lambda x,y:d[x]*m[y,x[0]]); assert M==I2-I3-U_D-P1
    E1=cs(lambda x,y:sum(m[x,i]*m[y,i] for i in range(n)))
    T=cs(lambda x,y:gg[x,y]); assert T==2*I2-t+U
    a=[[sum(w[x]*m[x,j] for x in lab if x[0]==i) for j in range(n)] for i in range(n)]; A=[sum(r) for r in a]; S2=sum(z*z for z in A)
    Xb=t*t-4*S2+2*sum(a[i][j]**2 for i in range(n) for j in range(n))
    F3=N0=X=N4=Q(0)
    free=lambda x,y:y not in adj[x]
    for R in permutations(range(n),3):
        labs=[[x for x in lab if x[0]==r] for r in R]
        for x in labs[0]:
            for y in labs[1]:
                if not free(x,y): continue
                for z in labs[2]:
                    if free(x,z) and free(y,z):
                        ww=w[x]*w[y]*w[z]; F3+=ww
                        for u in lab:
                            if u[0] in R: continue
                            k=(u in adj[x])+(u in adj[y])+(u in adj[z])
                            if k==0:N0+=ww*w[u]
                            else: N4+=(k-1)*ww*w[u]
                            if u in adj[x]: X+=ww*w[u]
    assert F3==n*(n-1)*(n-2)-(3*n-4)*t+4*I2+2*U+3*P
    assert N0==(n-3)*F3-3*X+N4
    K=cs(lambda x,y:(d[x]-m[x,y[0]])*s[x,y]); K1=cs(lambda x,y:m[x,y[0]]*s[x,y]); PD=cs(lambda x,y:d[x]*h[x,y])
    P2=cs(lambda x,y:m[x,y[0]]*h[y,x]); P3=cs(lambda x,y:m[x,y[0]]*h[x,y]); Pp=cs(lambda x,y:sum(m[x,i]*(m[y,i]-g[x,y,i]) for i in range(n)))
    e3=lambda x:sum(m[x,i]**3 for i in range(n))
    Xa=av(lambda x:(n-2)*(n-3)*d[x]-2*(n-3)*d[x]**2+d[x]**3+2*(n-3)*e2[x]-3*d[x]*e2[x]+2*e3(x))
    H=cs(lambda x,y:d[x]*d[y]); M2=cs(lambda x,y:m[x,y[0]]*m[y,x[0]]); B3=av(e3)
    PP=H-2*M+M2-E1; WW=cs(lambda x,y:(d[x]-m[x,y[0]])*gg[x,y]-sum(m[x,i]*g[x,y,i] for i in range(n)))
    assert X==Xa-Xb+2*PP-WW
    assert H==I2-B-PD-U_D and M2==J-B-P2-K1 and B3==J-M-P3-K1
    assert 2*PP-WW==2*I2-J-I3-3*M+2*M2-E1-K-U_D-PD-Pp
    Sl=(8*n-15)*U+(9*n-18)*P+3*(K+U_D+PD+Pp)+12*K1+6*P2+6*P3+N4
    assert N0==(n-3)*n*(n-1)*(n-2)-(6*n*n-22*n+21)*t+(16*n-45)*I2+3*Xb+15*B+15*M+3*E1+Sl
    union=all(v>=0 for v in s.values())
    if union:
        V=I2-t*t/n; E=B-I3/(n-1); cb=Q(16*n-42)+Q(12,n)+Q(6,n-1)-Q(15*(n-2),n-1)*(1+2*t/n); gq=Q(15*(n-2),n-1)
        G=n*(n-1)*(n-2)*(n-3)-(6*n*n-22*n+21+Q(9,n)-Q(6,n*n))*t+(19-Q(42,n)+Q(12,n*n)+Q(6,n*(n-1)))*t*t-gq*t**3/n**2
        assert cb>0 and t<=n-1
        assert N0>=G+cb*V+15*E+(8*n-27+Q(6,n))*U+(9*n-33)*P
        s7=J-I2/(n-1); assert t*(n-1-t)==n*V+(n-1)*(U+P+s7)
        assert N0>=Q(((n-1)*(n-2)*(n-3))**2,n*n)
    return union
rng=random.Random(5); c=0
for n in (4,5,6):
    for _ in range(60 if n<6 else 15): run(system(n,rng,'r')); c+=1
print('identities hold for',c,'systems without a condition')
rng=random.Random(11); u=0; c=0
while u<80 and c<20000:
    c+=1; n=rng.choice([5,5,6]);
    # blow-up of classes with uneven weights, a few conflicts removed
    N=rng.choice([n,n,n+1]); lab=[(i,a) for i in range(n) for a in range(N)]; w={}
    M=[[Q(1,N)]*N for _ in range(n)]
    for _ in range(rng.randint(0,4)):
        i,j=rng.sample(range(n),2); a,b=rng.sample(range(N),2); e=Q(1,rng.choice([2*N,3*N]));
        if M[i][a]>=e and M[j][b]>=e: M[i][a]-=e;M[i][b]+=e;M[j][b]-=e;M[j][a]+=e
    lab=[(i,a) for i,a in lab if M[i][a]>0]; w={p:M[p[0]][p[1]] for p in lab}
    adj={p:{q for q in lab if q[0]!=p[0] and q[1]==p[1]} for p in lab}
    for _ in range(rng.randint(0,3)):
        p=rng.choice(lab)
        if adj[p]: q=rng.choice(sorted(adj[p])); adj[p].discard(q); adj[q].discard(p)
    if any(sum(w[z] for z in adj[x]|adj[y])>1 for x in lab for y in adj[x]): continue
    assert run((n,lab,w,adj)); u+=1
assert u==80
print('identities and bounds hold for',u,'systems with the union condition')
# one variable
for n in range(5,400):
    N=n-1; b2=Q(15*(n-2),n*n*(n-1)); b1=-19+Q(57,n)-Q(42,n*n)-Q(6,n*(n-1)); b0=6*n*n-41*n+97-Q(96,n)+Q(36,n*n)
    for t in (Q(0),Q(1,3),Q(2),Q(7,2),Q(N),Q(9)):
        G=n*(n-1)*(n-2)*(n-3)-(6*n*n-22*n+21+Q(9,n)-Q(6,n*n))*t+(19-Q(42,n)+Q(12,n*n)+Q(6,n*(n-1)))*t*t-Q(15*(n-2),n-1)*t**3/n**2
        assert G-Q(((n-1)*(n-2)*(n-3))**2,n*n)==(N-t)*(b2*t*t+b1*t+b0)
    if n>=6:
        k=n-6; assert n*n*(b2*N*N+b1*N+b0)==6*k**4+84*k**3+404*k*k+714*k+216 and b1+2*N*b2<0
        assert b1+2*N*b2==-19+Q(87,n)-Q(102,n*n)-Q(6,n*(n-1))
        assert Q(16*n-42)+Q(12,n)+Q(6,n-1)-Q(15*(n-2),n-1)*(1+2*Q(N,n))>16*n-87
print('no violation')
