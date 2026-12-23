"""Test for the note large-n.md, with exact fractions. It is a test for slips in the formulas, not part of the proof.
Usage: python3 test_large_n.py [SEED] [SYSTEMS]
Names: g, p, xi, phi, tau, P as in the note; A = a_ij; xe = sigma_ij; S = Sigma; Vi, Vj = W_ij, W_ji; k4 = kappa; ph = E psi.
Printed for each statement: (number of cases, number of failures)."""
import random,itertools as I,sys
from fractions import Fraction as F
from math import comb
SEED=int(sys.argv[1]) if len(sys.argv)>1 else 1; COUNT=int(sys.argv[2]) if len(sys.argv)>2 else 25
rnd=random.Random(SEED); H=F(1,2)
def system(n,L,mode):
    W=8; w=[]
    for i in range(n):
        if mode=='ring': w.append([W//2]*2 if L==2 else [2]*4)
        else:
            c=sorted(rnd.sample(range(1,W),L-1)); w.append([b-a for a,b in zip([0]+c,c+[W])])
    Lb=len(w[0]); V=[(i,a) for i in range(n) for a in range(Lb)]; m=dict.fromkeys(V,0); C=set(); wt=lambda x:w[x[0]][x[1]]
    def put(x,y):
        if (x,y) not in C and m[x]+wt(y)<=W//2 and m[y]+wt(x)<=W//2: C.update([(x,y),(y,x)]); m[x]+=wt(y); m[y]+=wt(x)
    if mode=='ring':
        h=Lb//2
        for i in range(n):
            for a in range(h):
                for b in range(h,Lb):
                    if rnd.random()<.93: put((i,a),((i+1)%n,b))
    pr=[(x,y) for x in V for y in V if x[0]<y[0]]; rnd.shuffle(pr)
    for x,y in pr:
        if rnd.random()<(.8 if mode!='ring' else .3): put(x,y)
    return w,C,W
stat={}
def chk(name,ok):
    s=stat.setdefault(name,[0,0]); s[0]+=1; s[1]+=not ok
ratio={'k4':F(0),'L1':F(0),'PV2':F(0)}
for trial in range(COUNT):
    mode=rnd.choice(['ring','rand']); n=rnd.choice([4,5,5,6]); L=rnd.choice([2,2,3]) if mode=='rand' else rnd.choice([2,4])
    if L>=3 and n>5: n=5
    w,C,W=system(n,L,mode); L=len(w[0]); R=range(n); Q=range(L); mu=[[F(x,W) for x in r] for r in w]
    p=[[[sum((mu[j][b] for b in Q if ((i,a),(j,b)) in C),F(0)) if j!=i else F(0) for a in Q] for j in R] for i in R]   # p[i][j][a]
    s=[[sum(p[i][j][a] for j in R) for a in Q] for i in R]; tau=[sum(mu[i][a]*(H-s[i][a]) for a in Q) for i in R]; g=sum(tau)/2
    phi=[[tau[i]-(H-s[i][a]) for a in Q] for i in R]; ed=list(I.combinations(R,2)); xi={}; A={}; xe={}
    for i,j in ed:
        a_=sum(mu[i][a]*p[i][j][a] for a in Q); A[i,j]=a_
        for a in Q:
            for b in Q: xi[i,j,a,b]=(1 if ((i,a),(j,b)) in C else 0)-p[i][j][a]-p[j][i][b]+a_
        E2=sum(mu[i][a]*mu[j][b]*xi[i,j,a,b]**2 for a in Q for b in Q); xe[i,j]=4*E2-a_
        x=xe[i,j]; chk('(E1)',x>=a_*abs(1-4*a_)); chk('E xi^2<=a',E2<=a_)
        chk('E|xi|<=4a',sum(mu[i][a]*mu[j][b]*abs(xi[i,j,a,b]) for a in Q for b in Q)<=4*a_)
        Vi=[sum(mu[j][b]*xi[i,j,a,b]**2 for b in Q) for a in Q]; Vj=[sum(mu[i][a]*xi[i,j,a,b]**2 for a in Q) for b in Q]; chk('V<=9/16',max(Vi+Vj)<=F(9,16)); chk('V<=p+a/2',all(Vi[a]<=p[i][j][a]+a_/2 for a in Q))
        E4=sum(mu[i][a]*mu[j][b]*xi[i,j,a,b]**4 for a in Q for b in Q); vv=sum(mu[i][a]*Vi[a]**2 for a in Q); vw=sum(mu[j][b]*Vj[b]**2 for b in Q)
        lg=F(1,8)<a_<F(3,8); chk('step 2',16*(E4+3*E2**2-3*vv-3*vw)+a_/2>=-(F(5921,10) if lg else F(81,2))*x)
        if F(1,8)<a_<F(3,8):
            SA=[p[i][j][a]>F(1,4) for a in Q]; SB=[p[j][i][b]>F(1,4) for b in Q]
            l1=sum(mu[i][a]*mu[j][b]*abs(xi[i,j,a,b]-(SA[a]-H)*(SB[b]-H)) for a in Q for b in Q); chk('(E2) mean',l1<=6*x); 
            chk('formula (4)',sum(mu[i][a]*abs(Vi[a]-F(1,16)) for a in Q)<=F(39,4)*x)
            if x: ratio['L1']=max(ratio['L1'],l1/x)
            chk('(E2) weights',abs(sum(mu[i][a] for a in Q if SA[a])-H)<=8*x and abs(sum(mu[j][b] for b in Q if SB[b])-H)<=8*x)
    S=sum(xe.values()); chk('S<=3n/4',S<=F(3*n,4)); chk('sum a=n/4-g',sum(A.values())==F(n,4)-g)
    Xi=lambda i,j,ch: xi[(i,j,ch[i],ch[j])] if i<j else xi[(j,i,ch[j],ch[i])]
    m1=[F(0)]*5; oth=F(0); PV=F(0); EP=F(0); u4=v4=F(0); Fu=Fv=F(0); ph=F(0)
    for ch in I.product(Q,repeat=n):
        q=F(1)
        for i in R: q*=mu[i][ch[i]]
        hi=[sum(((i,ch[i]),(j,ch[j])) in C for j in R) for i in R]; h=sum(hi)//2; v=n-2*h; u=hi.count(0)
        X=[Xi(i,j,ch) for i,j in ed]; f=[phi[i][ch[i]] for i in R]; HH=sum(X)+sum(f)
        for k in range(1,5): m1[k]+=q*HH**k
        P=sum(comb(z,2) for z in hi); EP+=q*P; PV+=q*P*(v-F(n,2))**2
        v4+=q*v*(v-1)*(v-2)*(v-3); Fv+=q*v*(v-1)*(2*v-n-2); u4+=q*u*(u-1)*(u-2)*(u-3); ph+=q*(v*(v-1)*(v-2)*(v-3)-2*n*P*(v-F(n,2))**2)
        # 'Other' terms of kappa_4
        e=dict(zip(ed,X)); z=lambda i,j:e[(min(i,j),max(i,j))]; o=F(0)
        for i,j in ed: o+=12*z(i,j)*(f[i]**2*f[j]+f[i]*f[j]**2)+12*z(i,j)**2*f[i]*f[j]+4*z(i,j)**3*(f[i]+f[j])
        for j in R:
            for i in R:
                for k in R:
                    if len({i,j,k})==3:
                        if i<k: o+=24*z(i,j)*z(j,k)*f[i]*f[k]
                        o+=12*z(i,j)**2*z(j,k)*f[k]
        for i,j,k in I.combinations(R,3):
            t=z(i,j)*z(j,k)*z(i,k); o+=24*t*(f[i]+f[j]+f[k])+12*t*(z(i,j)+z(j,k)+z(i,k))
        for a,b,c,d in I.combinations(R,4):
            for (i,j,k,l) in ((a,b,c,d),(a,c,b,d),(a,b,d,c)): o+=24*z(i,j)*z(j,k)*z(k,l)*z(l,i)
        oth+=q*o
    k4=m1[4]-3*m1[2]**2; chk('EH=0',m1[1]==0)
    # paired part
    pa=F(0)
    for (i,j) in ed:
        E2=(xe[i,j]+A[i,j])/4; pa+=sum(mu[i][a]*mu[j][b]*xi[i,j,a,b]**4 for a in Q for b in Q)-3*E2**2
    for i in R:
        f2=sum(mu[i][a]*phi[i][a]**2 for a in Q); f4=sum(mu[i][a]*phi[i][a]**4 for a in Q); pa+=f4-3*f2**2
        cols=[[sum(mu[j][b]*(xi[i,j,a,b] if i<j else xi[j,i,b,a])**2 for b in Q) for a in Q] for j in R if j!=i]+[[phi[i][a]**2 for a in Q]]
        va=lambda c:sum(mu[i][a]*c[a]**2 for a in Q)-sum(mu[i][a]*c[a] for a in Q)**2
        pa+=3*(va([sum(c[a] for c in cols) for a in Q])-sum(va(c) for c in cols))
    chk('kappa4 decomposition',k4==pa+oth)
    lhs=16*k4+F(n,8); chk('Lemma 3',lhs>=-9833*S-12900*g)
    if S+g>0: ratio['k4']=max(ratio['k4'],-lhs/(S+g))
    chk('Lemma 1, first part',EP<=S/4); chk('Lemma 1, second part',PV<=S/4*(n+4*g*g+44*g+123)); 
    if S: ratio['PV2']=max(ratio['PV2'],PV/(S/4))
    fall=n*(n-1)*(n-2)*(n-3); F4=4*sum(mu[i][a]*phi[i][a]**2 for i in R for a in Q)
    Q2=S-g+4*g*g+F4; varh=m1[2]; EV3=8*g**3+24*g*varh-8*m1[3]; EV4=16*g**4+96*g*g*varh-64*g*m1[3]+16*m1[4]
    c3=2*n-6;c2=F(3*n*n,2)-9*n+11;c1=F(n**3,2)-F(9*n*n,2)+11*n-6
    chk('expansion (v)_4',v4-F(fall,16)==EV4-F(3*n*n,16)+F(n,8)+c3*EV3+c2*Q2+2*c1*g); chk('E psi<=E(u)_4',ph<=u4)
    chk('formula (1)',4*g*g+4*varh==F(n,4)+Q2); chk('formula (2)',Fv>=(2*n-25)*S+(n*n-8*n-54)*g+(8*n-16)*g*g)
    chk('third moment',m1[3]<=F(21,16)*S+F(31,8)*g)
for k,v in stat.items(): print(f'{k:28s}',tuple(v))
# Step 2 of the proof of Theorem A, and the final comparisons
Fk=lambda k,n:k*(k-1)*(2*k-n-2); gam=lambda n:6*F(n+4,n-8)**2; bad=0
for n in (9,12,20,50,100):
    for v in range(-3*n,n+1):
        for u in range(max(v,0),n+1): bad+=Fk(v,n)-Fk(u,n)>gam(n)*(u-v)*(v-F(n,2))**2
print('F(u)>=F(v)-gamma(u-v)V^2, failures',bad)
A3=lambda n:2*n-25-gam(n)/4*(n+123)>=0 and n*n-8*n-54-F(33,4)*gam(n)*n>=0 and 8*n-16-F(3,4)*gam(n)*n>=0
B4=lambda n:n*n-90*n+74>=9833 and n**3-27*n*n-F(315,2)*n+163>=12900
print('Theorem A: 510, 511',A3(510),A3(511),' Theorem B: 153, 154',B4(153),B4(154))
sys.exit(1 if bad or any(v[1] for v in stat.values()) else 0)
