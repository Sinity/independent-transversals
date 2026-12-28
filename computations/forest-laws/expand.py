"""Attach a rooted forest at row 0 of an explicitly weighted exterior. See README.md."""
import argparse
import json
import sys
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from stitch import Forest, HALF, masks, measure, need, pair_cost, port


def exterior(data):
    """Produce normalized conditional Gram kernels, checking input rather than trusting flags."""
    rows=list(map(measure,data['rows']))
    n=len(rows)
    need(n>=1,'missing exterior root')
    load=[[Q(0)]*len(p) for p in rows]
    edges=set()
    for i,j,B in data['links']:
        need(0<=i<n and 0<=j<n and i!=j,'invalid exterior link')
        for a,b in B:
            need(0<=a<len(rows[i]) and 0<=b<len(rows[j]),'invalid exterior label')
            edges.add(((i,a),(j,b)) if i<j else ((j,b),(i,a)))
    for (i,a),(j,b) in edges:
        load[i][a]+=rows[j][b]
        load[j][b]+=rows[i][a]
    need(max(map(max,load))<=HALF,'exterior overload')
    words,weights=zip(*data['law'],strict=True)
    table=defaultdict(Q)
    for word,w in zip(words,measure(weights)):
        need(len(word)==n and all(0<=x<len(p) for p,x in zip(rows,word)),'invalid word')
        need(all(word[i]!=a or word[j]!=b for (i,a),(j,b) in edges),'illegal exterior word')
        table[tuple(word)]+=w
    p=rows[0]
    q=len(p)
    root=[sum(w for word,w in table.items() if word[0]==a) for a in range(q)]
    need(root==p,'exterior root has incorrect marginal')
    kernels={}
    for mask in [()]+list(masks(n-1)):
        S=tuple(j+1 for j in mask)
        v=defaultdict(lambda:[Q(0)]*q)
        for word,w in table.items():
            a=word[0]
            v[tuple(word[i] for i in S)][a]+=w/p[a]
        K=[[Q(0)]*q for _ in p]
        for z,r in v.items():
            den=Q(1)
            for i,k in zip(S,z):den*=2*rows[i][k]
            for a,b in product(range(q),repeat=2):
                K[a][b]+=r[a]*r[b]/den
        hidden,shown=pair_cost(p,K,[[Q(1)]*q for _ in p])
        need(shown<=HALF and (not S or hidden<=HALF),'exterior law fails projection test')
        kernels[S]=K
    return rows,load,table,kernels


def expand(old,tree,exact=False):
    """Certify the compact joined law, or return an actual failing mask for this choice."""
    rows,load,table,old_k=exterior(old)
    p=rows[0]
    need(len(tree.components)==1 and p==tree.p[0],'use a connected tree with the same root law')
    need(all(a+b<=HALF for a,b in zip(load[0],tree.load[0])),'shared root overloaded')
    scores={S:port(p,tree.load[0],[row[i] for i,row in enumerate(K)])[0] for S,K in old_k.items()}
    fast=max(scores.values())<=1
    answer={'joined_rows':len(rows)+tree.n-1,'profile_bound':max(scores.values()),
            'profile_pass':fast,'exact_joins':0,'law_pass':True}
    if fast and not exact:
        return answer
    for inds in masks(tree.n-1):
        T=tuple(i+1 for i in inds)
        K=tree.boundary(0,T)
        for S,oldK in old_k.items():
            costs=pair_cost(p,oldK,K)
            answer['exact_joins']+=1
            if max(costs)>HALF:
                need(not fast,'inconsistent sufficient test')
                answer.update(law_pass=False,old_nonroot=S,new_nonroot=T,
                              root_recorded=costs[1]>=costs[0],collision=max(costs))
                return answer
    return answer


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('old')
    parser.add_argument('tree')
    parser.add_argument('--exact',action='store_true',help='check every join even when the profile suffices')
    args=parser.parse_args()
    old=json.loads(Path(args.old).read_text())
    tree=Forest(**json.loads(Path(args.tree).read_text()))
    print(json.dumps(expand(old,tree,args.exact),default=str))


if __name__=='__main__':
    main()
