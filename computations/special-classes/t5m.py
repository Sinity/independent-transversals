# item 5, finder's version: segment rewiring then immediate averaging; mixed with nested-half rows. exact
import random
from fractions import Fraction as F
src=open('t5.py').read().split('cnt=0;over=0')[0]; exec(src)
random.seed(11)
def nested(t,mass,i,H):
    vs={v for (u,v) in t if u[0]==i}
    for p in H:
        for q in H:
            if p<q:
                x=[t.get(((i,p),v),0)-t.get(((i,q),v),0) for v in vs]
                if any(c>0 for c in x) and any(c<0 for c in x): return False
    return True
def segments(mass,t,i,blocks):
    # blocks: two dicts v->length in [0,1]; row i becomes interval pieces, 0/1 conflicts
    m=dict(mass);T={k:v for k,v in t.items() if k[0][0]!=i and k[1][0]!=i};lab=[];halves=[[],[]]
    for h,B in enumerate(blocks):
        cuts=sorted({F(0),F(1)}|set(B.values()))
        for lo,hi in zip(cuts,cuts[1:]):
            k=len(lab);lab.append(hi-lo);halves[h].append(k)
            for v,c in B.items():
                if c>=hi: T[(i,k),v]=T[v,(i,k)]=F(1)
    m[i]=lab;return m,T,halves
def average(mass,t,i,halves):
    ab={}
    for h,H in enumerate(halves):
        for p in H:
            for (u,v),c in t.items():
                if u==(i,p): ab.setdefault(v,[F(0),F(0)])[h]+=mass[i][p]*c
    return two(mass,t,i,ab)
st=dict(nested=0,one=0,two=0,maxload_mid=0,mixed=0,strict=0)
for trial in range(5000):
    n=random.choice((3,3,4));d=random.choice((2,2,3)) if n==3 else 2;q=2*d;R=range(n)
    mass={i:[F(1,d)]*q for i in R};t={};deg={}
    nest=[i for i in R if random.random()<.5];HH=[list(range(d)),list(range(d,q))]
    E=[((i,a),(j,b)) for i in R for j in range(i) for a in range(q) for b in range(q)];random.shuffle(E)
    for u,v in E+E:
        if (u,v) in t or deg.get(u,0)>=d or deg.get(v,0)>=d: continue
        t[u,v]=t[v,u]=F(1)
        if all(nested(t,mass,i,H) for i in nest if i in(u[0],v[0]) for H in HH): deg[u]=deg.get(u,0)+1;deg[v]=deg.get(v,0)+1
        else: del t[u,v],t[v,u]
    z=Z(mass,t,list(R));assert z>=2;order=list(R);random.shuffle(order);kinds=set()
    for i in order:
        if i in nest:
            assert all(nested(t,mass,i,H) for H in HH)
            mass,t=average(mass,t,i,HH);k='nested'
        else:
            r={}
            for (u,v),c in t.items():
                if u[0]==i:r[v]=r.get(v,0)+c*mass[i][u[1]]
            P=sorted({v[0] for v in r});mm=[sum(mass[j][v[1]]*c for v,c in r.items() if v[0]==j) for j in P]
            assert max(r.values(),default=0)<=1
            if len(P)<=1: bl=[{v:c/2 for v,c in r.items()}]*2;k='one'
            elif len(P)==2 and max(mm)<=1: bl=[{v:c for v,c in r.items() if v[0]==j} for j in P];k='two'
            else: continue
            m2,t2,hs=segments(mass,t,i,bl);z1=Z(m2,t2,list(R));assert z1<=z
            st['maxload_mid']=max(st['maxload_mid'],degs(m2,t2))
            mass,t=average(m2,t2,i,hs);assert Z(mass,t,list(R))==z1  # averaging is exact here
        z2=Z(mass,t,list(R));assert z2<=z and degs(mass,t)<=1;st['strict']+=z2<z;z=z2;st[k]+=1;kinds.add(k)
    st['mixed']+=('nested' in kinds and len(kinds)>1)
print(st)
