"""Exact finite controls for the forest construction. Run with python3 -IB."""
import sys
import json
from pathlib import Path
from collections import defaultdict
from itertools import product
from fractions import Fraction as Q
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from stitch import Forest, HALF, dot, masks, need, pair_cost, phi, port, quad


def adverse(n=32):
    """The two ends are distinct near-saturated links with a three-label obstruction between."""
    need(n==32,'this fixture uses 32 labels')
    heavy=[[i,(i+j)%24] for i in range(24) for j in range(15)]
    mid=[[k,i] for k in range(3) for i in range(32) if i>=24 or i//8==k]
    return dict(rows=[[1]*n for _ in range(4)],
                links=[[0,1,[[a,b+3] for a,b in heavy]],[1,2,mid],[2,3,heavy]])


def adverse_check():
    data=adverse()
    # Row order Z,P,X,Y. P labels 3 through 26 face Z, 0 through 2 face X.
    G=Forest(**data)
    need(Q(24*9,32**2)<Q(1,4),'failed cut')
    need(Q(41,27)>Q(3,2),'strict separation')
    costs={S:G.cost(S) for S in masks(4)}
    need(max(costs.values())==HALF and all(costs[i,]==HALF for i in range(4)),'d16 masks')
    K=G.boundary(1,[2,3])
    need(K[0][0]>1 and K[0][0]==K[1][1]==K[2][2],'pointwise failure')
    # Test the nontrivial hidden transfer on the X--Y link.
    i,j,c,f=G.edges[-1]
    Z=[Q(64,63)]*24+[Q(20,21)]*8
    need(c==Q(8,53) and dot(G.p[j],Z)==1,'tilt data')
    m=[dot(row,Z) for row in G.F[i,j]]
    need(m[24]>1,'Jensen failure')
    theta=1-c/2
    P=[p*z for p,z in zip(G.p[j],Z)]
    W=[sum(max(0,dot([a*b for a,b in zip(row,col)],P)-c)
           for col in f)/(32*theta) for row in f]
    need(dot(G.p[i],W)<=1 and max(W[:24])<=phi(Q(15,32)) and max(W[24:])<=1,'hinge')
    print('d16',G.summary(),'masks',len(costs),'pair cost',costs[2,3],'full',costs[0,1,2,3])
    print('d16 conditional normalized pair',K[0][0],'Jensen',m[24],
          'hinge',W[0],W[24],'mean',dot(G.p[i],W))
    # A tight joint cut at a supported but irregular p. Verify exactly all cross tests.
    for A in [(0,),()]:
        old=G.boundary(1,A)
        for B in [(2,),(3,),(2,3)]:
            new=G.boundary(1,B)
            both=pair_cost(G.p[1],old,new)
            need(both==(costs[A+B],costs[tuple(sorted(A+B+(1,)))]),'join identity')


def explicit(data):
    G=Forest(**data)
    remaining=[set(map(tuple,b)) for _,_,b in data['links']]
    table={}
    for word in product(*(range(len(p)) for p in G.p)):
        p=Q(1)
        for i,k in enumerate(word):p*=G.p[i][k]
        for i,j,c,f in G.edges:p*=f[word[i]][word[j]]
        if not p:continue
        need(p>0 and all((word[i],word[j]) not in B
             for (i,j,_),B in zip(data['links'],remaining)),'illegal output')
        table[word]=p
    need(sum(table.values())==1,'law mass')
    n=0
    for S in masks(G.n):
        marginal=defaultdict(Q)
        for w,p in table.items():marginal[tuple(w[i] for i in S)]+=p
        value=Q(0)
        for z,p in marginal.items():
            w=Q(1)
            for i,k in zip(S,z):w*=2*G.p[i][k]
            value+=p*p/w
        need(value==G.cost(S)<=HALF,'explicit mask mismatch')
        if len(S)==1:need(value==HALF,'marginal')
        n+=1
    print('explicit',G.summary(),'words',len(table),'masks',n)
    for C in G.components:
        for i in C:
            for S in masks(G.n):
                if not set(S)<=C-{i}:continue
                L=G.boundary(i,S)
                for k,load in enumerate(G.load[i]):
                    need(L[k][k]<=phi(load),'root profile')
                need(sum(p*L[k][k] for k,p in enumerate(G.p[i]))<=1,'mean')
                need(quad(G.p[i],L)==G.cost(S),'hidden root')


def controls():
    p=[Q(1,2),Q(1,3),Q(1,6)]
    load=[Q(1,2),Q(1,4),Q(0)]
    score,w=port(p,load,[Q(5,4),Q(3,4),Q(3,4)])
    need(w==[Q(4,3),Q(1),Q(0)] and score==Q(13,12),'sharp port')
    need(port(p,load,[Q(1)]*3)[0]==1,'flat port')
    print('port',score,'maximizer',list(map(str,w)))
    # Exact obstruction to the provisional scalar operator implication.
    s=Q(1,100)
    Y=[HALF,HALF]
    X=[s,1-s]
    T=Forest([X,Y],[[0,1,[(0,0)]]])
    H=[Q(3,2),HALF]
    L=[dot(row,H) for row in T.F[0,1]]
    lhs=sum(p*(1-u/2)*r*r for p,u,r in zip(X,T.load[0],L))
    rhs=sum(p*(Q(3,4)+v/2)*r*r for p,v,r in zip(Y,T.load[1],H))
    need(dot(Y,H)==1 and lhs==1+Q(1,396)-Q(1,1600)>1>rhs,'strong operator')
    print('strong operator',lhs,rhs)
    for edges in [[(0,1,[(0,0)]),(1,2,[(1,0)]),(2,0,[(1,1)])],
                  [(0,1,[(0,0)]),(0,2,[(0,1)])]]:
        try:Forest([[1,1]]*3,edges)
        except ValueError as ex:need('cycle' in str(ex) or 'load' in str(ex),'wrong rejection')
        else:raise ValueError('invalid input accepted')


def expansion_check():
    from expand import expand
    old=json.loads((here/'triangle.json').read_text())
    G=Forest(**json.loads((here/'example.json').read_text()))
    quick=expand(old,G)
    exact=expand(old,G,True)
    need(quick['profile_pass'] and exact['law_pass'] and exact['exact_joins']==124,'triangle graft')
    print('triangle',exact)
    # Atlas's old edgeless exterior with six-cycle correlation, not an obstruction to existence.
    B=[[a,b] for a in range(3) for b in range(3) if a!=b]
    T=Forest([[1]*4]*2,[[0,1,B]])
    law=[[[i,j],x] for i,row in enumerate(T.edges[0][-1]) for j,x in enumerate(row) if x]
    empty={'rows':[[1]*4]*2,'links':[],'law':law}
    bad=expand(empty,T)
    need(not bad['law_pass'] and bad['collision']==Q(14,27) and bad['root_recorded'],'bad graft')
    print('rejected fixed law',bad)
    weak=Forest([[1]*4]*2,[[0,1,[[0,0]]]])
    good=expand(empty,weak)
    need(not good['profile_pass'] and good['law_pass'] and good['exact_joins']==2,'fallback')
    print('strictly stronger exact test',good)


if __name__=='__main__':
    explicit(json.loads((here/'example.json').read_text()))
    explicit({'rows':[[1,2,2],[1,3,2],[1,1],[3,2,1]],'links':[[0,1,[(0,1),(1,0),(2,2)]]]})
    controls()
    adverse_check()
    expansion_check()
    length=1200
    chain=Forest([[1,1]]*length,[[i,i+1,[(1,0)]] for i in range(length-1)])
    need(chain.cost([0,length-1])==HALF,'long hidden path')
    print('long path',length,'endpoint collision',HALF)
