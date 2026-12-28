"""Exact weighted row forest laws and a single-port expansion test. Python 3.10+."""
import argparse
import json
from fractions import Fraction as Q
from math import lcm
from itertools import product

HALF=Q(1,2)


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def phi(load):
    return 1/(Q(1)-load/2)


def measure(masses):
    need(masses and all(type(x) in (str,int,Q) for x in masses),
         'provide positive integers or rational strings')
    row=list(map(Q,masses))
    need(min(row)>0,'nonpositive mass')
    return [x/sum(row) for x in row]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def transpose(A):
    return [list(row) for row in zip(*A,strict=True)]


def linear(A,b):
    # The nonsingular substochastic case in Section 2 of the paper.
    M=[a+[v] for a,v in zip(A,b,strict=True)]
    for k in range(len(M)):
        j=next(i for i in range(k,len(M)) if M[i][k])
        M[j],M[k]=M[k],M[j]
        pivot=M[k][k]
        M[k]=[a/pivot for a in M[k]]
        for i,row in enumerate(M):
            if i!=k and row[k]:
                M[i]=[x-row[k]*y for x,y in zip(row,M[k])]
    return [row[-1] for row in M]


def coupling(x,y,blocked):
    """Probability rows supplied normalized. Output f and c of the additive edge."""
    n,m=len(x),len(y)
    P=x+y
    N=n+m
    need(sum(x)==sum(y)==1 and min(P)>0,'invalid probabilities')
    adj=[set() for _ in P]
    for i,j in blocked:
        need(0<=i<n and 0<=j<m,'label outside row')
        adj[i].add(n+j)
        adj[n+j].add(i)
    loads=[sum((P[j] for j in v),Q(0)) for v in adj]
    need(max(loads)<=HALF,'edge overload')
    seen=set()
    for start in range(N):
        if start in seen: continue
        component=set()
        todo=[start]
        while todo:
            k=todo.pop()
            if k not in component:
                component.add(k)
                todo.extend(sorted(adj[k]-component))
        seen.update(component)
        if all(loads[i]==HALF for i in component):
            c=Q(0)
            w=[Q(i in component) for i in range(N)]
            break
    else:
        c=Q(1)
        M=[[Q(i==j)*(1-loads[i])-P[j]*(j in adj[i]) for j in range(N)] for i in range(N)]
        w=linear(M,[1-v for v in loads])
    scale=dot(w[:n],x)
    need(scale==dot(w[n:],y)>0,'edge normalization')
    c/=scale
    w=[q/scale for q in w]
    need(min(w)>=c>=0,'negative potential')
    f=[[Q(0) if n+j in adj[i] else w[i]+w[n+j]-c for j in range(m)] for i in range(n)]
    need(all(dot(row,y)==1 for row in f) and all(dot(row,x)==1 for row in transpose(f)),
         'edge marginal')
    need(sum(x[i]*y[j]*f[i][j]**2 for i in range(n) for j in range(m))==2-c,'edge cost')
    return f,c


def port(prob,load,profile):
    """Sharp test against every admissible multiplier at a port. Return value and maximizer."""
    need(sum(prob)==1 and min(prob)>0 and len(load)==len(profile)==len(prob),'port shape')
    need(min(load)>=0 and max(load)<=HALF and min(profile)>=0,'port data')
    W=[Q(0)]*len(prob)
    left=Q(1)
    for i in sorted(range(len(prob)),key=profile.__getitem__,reverse=True):
        W[i]=min(phi(Q(load[i])),left/prob[i])
        left-=W[i]*prob[i]
    need(left==0,'port capacity')
    return sum(a*b*c for a,b,c in zip(prob,profile,W)),W


def scaled(A):
    d=lcm(*(x.denominator for row in A for x in row))
    return [[int(d*x) for x in row] for row in A],d


def multiply(A,B):
    Bt=transpose(B)
    return [[dot(row,col) for col in Bt] for row in A]


def sandwich(U,K):
    """U K U^T, with common denominators cleared during matrix multiplication."""
    A,a=scaled(U)
    B,b=scaled(K)
    C=multiply(multiply(A,B),transpose(A))
    return [[Q(v,a*a*b) for v in row] for row in C]


def quad(p,K):
    return dot(p,[dot(p,row) for row in K])


def pair_cost(prob,old,new):
    """Given two normalized conditional Gram kernels, return mass-two costs (root hidden, shown)."""
    return (sum(prob[i]*prob[j]*old[i][j]*new[i][j] for i,j in product(range(len(prob)),repeat=2)),
            HALF*sum(p*old[i][i]*new[i][i] for i,p in enumerate(prob)))


class Forest:
    """rows is a list of mass lists. Each link [i,j,[[a,b],...]] uses 0-based indices."""
    def __init__(self,rows,links):
        self.p=[measure(row) for row in rows]
        need(bool(rows),'no rows')
        self.n=len(rows)
        self.adj=[[] for _ in rows]
        self.load=[[Q(0)]*len(row) for row in rows]
        self.edges=[]
        self.F={}
        ids=list(range(self.n))
        def find(i):
            while ids[i]!=i:
                ids[i]=ids[ids[i]]
                i=ids[i]
            return i
        for i,j,B in links:
            need(0<=i<self.n and 0<=j<self.n and i!=j,'invalid endpoints')
            if not B:continue
            left,right=find(i),find(j)
            need(left!=right,'cycle or repeated link')
            ids[right]=left
            blocked=set(map(tuple,B))
            x,y=self.p[i],self.p[j]
            for a,b in blocked:
                need(0<=a<len(x) and 0<=b<len(y),'label outside row')
                self.load[i][a]+=y[b]
                self.load[j][b]+=x[a]
            need(max(self.load[i]+self.load[j])<=HALF,'total forbidden load exceeds 1/2')
            self.adj[i].append(j)
            self.adj[j].append(i)
            f,c=coupling(x,y,blocked)
            self.edges.append((i,j,c,f))
            for u,v,T in [(i,j,f),(j,i,transpose(f))]:
                self.F[u,v]=[[self.p[v][k]*val for k,val in enumerate(row)] for row in T]
        groups={}
        for i in range(self.n):
            groups.setdefault(find(i),set()).add(i)
        self.components=list(groups.values())

    def _tree(self,root,S):
        """Postorder without recursion, so long paths need no change of interpreter limits."""
        parent={root:None}
        order=[root]
        for i in order:
            for j in self.adj[i]:
                if j!=parent[i]:
                    parent[j]=i
                    order.append(j)
        results={}
        for i in reversed(order):
            p=self.p[i]
            n=len(p)
            K=None
            for j in self.adj[i]:
                if j==parent[i] or j not in results:continue
                A=sandwich(self.F[i,j],results.pop(j))
                if K is None:
                    K=A
                else:
                    K=[[v*w for v,w in zip(a,b)] for a,b in zip(K,A)]
            if i in S:
                diag=[(K[k][k] if K is not None else Q(1))/(2*p[k]) for k in range(n)]
                K=[[diag[k] if l==k else Q(0) for l in range(n)] for k in range(n)]
            if K is not None:
                results[i]=K
        return results.get(root)

    def cost(self,mask):
        """Exact c_S in mass-two coordinates for this one law. Empty cost is 1."""
        S=set(mask)
        need(S<=set(range(self.n)),'mask outside rows')
        cost=Q(1)
        for C in self.components:
            if not S&C:continue
            r=min(C&S)
            cost*=quad(self.p[r],self._tree(r,S))
        return cost

    def boundary(self,root,mask):
        """Normalized Gram kernel conditional on root. Excludes the root from the mask."""
        S=set(mask)
        C=next(C for C in self.components if root in C)
        need(S<=C-{root},'use other rows of the rooted component')
        return self._tree(root,S) if S else [[Q(1)]*len(self.p[root]) for _ in self.p[root]]

    def summary(self,show_law=False):
        result={'rows':self.n,'components':len(self.components),
                'max_load':str(max(map(max,self.load))),
                'proved_all_masks':True,'edge_slack':[str(c) for _,_,c,_ in self.edges]}
        if show_law:
            result['rows_probability']=self.p
            result['edge_densities']=[[i,j,f] for i,j,_,f in self.edges]
        return result


def masks(n):
    for bits in range(1,1<<n):
        yield tuple(i for i in range(n) if bits>>i&1)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',help='JSON object with rows, links')
    parser.add_argument('--law',action='store_true',help='include row laws and edge densities')
    parser.add_argument('--mask',type=int,nargs='+',help='evaluate these zero-based rows')
    parser.add_argument('--all',action='store_true',help='also evaluate all masks, exponential')
    args=parser.parse_args()
    with open(args.file,encoding='utf-8') as fp:
        data=json.load(fp)
    G=Forest(data['rows'],data['links'])
    result=G.summary(args.law)
    if args.mask:result['collision']=G.cost(args.mask)
    if args.all:
        values={','.join(map(str,S)):G.cost(S) for S in masks(G.n)}
        need(max(values.values())<=HALF,'unexpected projection violation')
        result['collisions']=values
    print(json.dumps(result,default=str))


if __name__=='__main__':
    main()
