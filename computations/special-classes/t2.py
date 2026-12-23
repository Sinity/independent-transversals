# subdivided systems: exact integer counts, random + annealing to minimum
import random,sys
random.seed(int(sys.argv[1]))
def count(d,k,paths,adj):
    # paths: (i,j,len); adj[path] list of link bitmask matrices L[a]=mask of conflicts in next row
    q=2*d; full=(1<<q)-1
    K=[]
    for (i,j,l),links in zip(paths,adj):
        M=[]
        for a in range(q):
            v=[0]*q; v[a]=1
            for L in links:
                w=[0]*q
                for x in range(q):
                    if v[x]:
                        m=full&~L[x]
                        for y in range(q):
                            if m>>y&1: w[y]+=v[x]
                v=w
            M.append(v)
        K.append((i,j,M))
    tot=0
    st=[0]*k
    def rec(i,w):
        nonlocal tot
        if i==k: tot+=w; return
        for a in range(q):
            st[i]=a; u=w
            for (x,y,M) in K:
                if max(x,y)==i: u*=M[st[x]][st[y]]
                if not u: break
            if u: rec(i+1,u)
    rec(0,1); return tot
def rows_of(k,paths):
    n=k; R=[]
    for (i,j,l) in paths:
        R.append([i]+list(range(n,n+l-1))+[j]); n+=l-1
    return n,R
def run(name,d,k,paths,steps):
    q=2*d; n,R=rows_of(k,paths); m=len(paths)
    adj=[[[0]*q for _ in range(l)] for (_,_,l) in paths]; deg=[[0]*q for _ in range(n)]
    slots=[(p,s) for p,(i,j,l) in enumerate(paths) for s in range(l)]
    def toggle(p,s,a,b):
        adj[p][s][a]^=1<<b; on=adj[p][s][a]>>b&1; e=1 if on else -1
        deg[R[p][s]][a]+=e; deg[R[p][s+1]][b]+=e
    cur=count(d,k,paths,adj); best=cur
    import math
    for it in range(steps):
        T=.3*(1-it/steps)+.005
        ch=[]
        p,s=random.choice(slots);a=random.randrange(q);b=random.randrange(q)
        toggle(p,s,a,b);ch.append((p,s,a,b))
        # repair overload by removing random conflict
        for (r,x) in ((R[p][s],a),(R[p][s+1],b)):
            while deg[r][x]>d:
                c=[]
                for (P,S) in slots:
                    if R[P][S]==r: c+=[(P,S,x,y) for y in range(q) if adj[P][S][x]>>y&1]
                    if R[P][S+1]==r: c+=[(P,S,y,x) for y in range(q) if adj[P][S][y]>>x&1]
                c=[z for z in c if z!=(p,s,a,b)]
                z=random.choice(c);toggle(*z);ch.append(z)
        v=count(d,k,paths,adj)
        if v<=cur or random.random()<math.exp((math.log(cur)-math.log(v))/T): cur=v;best=min(best,v)
        else:
            for z in reversed(ch): toggle(*z)
        assert v>=2**max(1,m-k)*d**n,(name,d,v)
    print(name,'d',d,'n',n,'min',best,'2d^n',2*d**n,'claimed 2^(m-k)d^n',2**(m-k)*d**n,'ratio',best/(2**max(1,m-k)*d**n),flush=True)
th=lambda ls:[(0,1,l) for l in ls]
K4=lambda l:[(i,j,l) for i in range(4) for j in range(i)]
for d,st in ((1,1500),(2,6000),(3,2500)):
    run('theta222',d,2,th([2,2,2]),st);run('theta223',d,2,th([2,2,3]),st);run('theta333',d,2,th([3,3,3]),st)
    run('theta3333',d,2,th([3]*4),st);run('theta23333',d,2,th([2,3,3,3,3]),st)
    run('theta2345',d,2,th([2,3,4,5]),st)
    if d<3:
        run('K3doubled3',d,3,[(0,1,3),(0,1,2),(1,2,3),(1,2,3),(0,2,3),(0,2,2)],st//4); run('K4-3',d,4,K4(3),st//4)
