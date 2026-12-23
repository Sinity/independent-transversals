# chain of t blocks, d=2; group size d/2=1; second division crosses the first
from itertools import product,combinations
def build(t,d=2):
    n=5*t+1; h=d//2; com=[5*b for b in range(t+1)]
    adj=set()
    def join(X,Y):
        for x in X:
            for y in Y: adj.add((x,y)); adj.add((y,x))
    A=lambda c:[[(c,a) for a in range(d)],[(c,a) for a in range(d,2*d)]]
    B=lambda c:[[(c,a) for a in range(2*d) if (a//h)%2==k] for k in (0,1)]
    for b in range(t):
        r=[5*b+1+i for i in range(4)]; g=lambda i,q:[(r[i],q*h+a) for a in range(h)]
        for om in range(4):
            T=[i for i in range(4) if i!=om]
            for i,j in combinations(T,2): join(g(i,om),g(j,om))   # row i: group om, own index = special
        L=B(com[b]);R=A(com[b+1])
        join(L[0],g(0,0));join(L[1],g(1,1));join(R[0],g(2,2));join(R[1],g(3,3))
    return n,d,adj
def IT(n,d,adj):
    nb={}
    for x,y in adj: nb.setdefault(x,set()).add(y)
    def rec(i,ch):
        if i==n: return 1
        return sum(rec(i+1,ch+[(i,a)]) for a in range(2*d) if not any(c in nb.get((i,a),()) for c in ch))
    return rec(0,[]),nb
for t in (1,2):
    n,d,adj=build(t); c,nb=IT(n,d,adj)
    E=len(adj)//2; S=0
    for v,N in nb.items():
        for j in set(x[0] for x in N):
            k=sum(x[0]==j for x in N); S+=k*(d-k)
    print(t,n,'max deg',max(map(len,nb.values())),'E/d2',E/d**2,'n-1',n-1,'S',S/d**3,'IT/d^n',c/d**n,'formula',2*4.75**t)
