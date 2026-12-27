"""Independent exact check of the T_6 certificates. Python standard library.
No use of the search routines, numerical solvers or prior checkers.
"""
from pathlib import Path
from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import gzip, json
from fractions import Fraction
HERE=Path(__file__).parent
def pairs(rows):
    return [(i,j) for i,j in combinations(range(len(rows)),2) if rows[i]!=rows[j]]
def normalize(rows,vertices):
    groups=defaultdict(list)
    for i in vertices:groups[rows[i]].append(i)
    order=sorted(groups.values(),key=lambda g:(-len(g),g))
    translation={v:i for i,v in enumerate(v for g in order for v in g)}
    return tuple(i for i,g in enumerate(order) for v in g),translation
@lru_cache(None)
def orbit_table(rows):
    """Union-find with generators for swaps in rows and swaps of equal-size rows."""
    edges=pairs(rows)
    groups=defaultdict(list)
    for i,r in enumerate(rows):groups[r].append(i)
    swaps=[[(i,j)] for g in groups.values() for i,j in zip(g,g[1:])]
    swaps.extend(list(zip(a,b)) for a,b in combinations(groups.values(),2) if len(a)==len(b))
    parent=list(range(1<<len(edges)))
    def get(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    for sw in swaps:
        p=list(range(len(rows)))
        for i,j in sw:p[i],p[j]=p[j],p[i]
        change=[1<<edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges]
        image=[0]*len(parent)
        for k in range(1,len(parent)):
            first=k & -k
            h=image[k]=image[k^first]|change[first.bit_length()-1]
            if h<k:
                x,y=get(h),get(k)
                parent[max(x,y)]=min(x,y)
    return [get(k) for k in range(len(parent))]
def basis(rows,edges):
    nr,rename=normalize(rows,sorted(set(v for f in edges for v in f)))
    mat=pairs(nr)
    key=sum(1<<mat.index(tuple(sorted((rename[i],rename[j])))) for i,j in edges)
    return nr,orbit_table(nr)[key]
def verify(n,doc):
    assert doc['rows']==n and doc['draws']==6 and n in (6,7)
    goal=Fraction(2 if n==6 else 7,64)
    assert Fraction(doc['goal'])==goal
    den=int(doc['denominator']);assert den>0
    groups=defaultdict(Counter)
    count=Counter()
    for rows,edges,slack,c in doc['terms']:
        assert int(c)>0 and len(rows)+len(slack)==6 and len(slack)<=2
        assert set(rows)==set(range(max(rows)+1)) and max(rows)<n
        assert all(0<=i<len(rows) for i in slack)
        edges=[tuple(sorted(f)) for f in edges]
        assert len(edges)==len(set(edges)) and all(e in pairs(rows) for e in edges)
        count[len(slack)]+=1
        groups[tuple(rows),tuple(slack)][tuple(sorted(edges))]+=int(c)
    # Positive plain terms cover every six-distinct-row graph with a wedge.
    unique=tuple(range(6))
    idx=pairs(unique)
    present={basis(unique,pat) for pat in groups[unique,()] if pat}
    assert any(len(set(rr))==len(ss)==1 for rr,ss in groups)
    for mask in range(1<<15):
        es=[e for j,e in enumerate(idx) if mask>>j&1]
        if len(set(v for e in es for v in e))<2*len(es):
            assert basis(unique,es) in present
    groups[unique,()][()]-=den
    coordinates=Counter({((),0):den*goal*4})
    for (rows,slacks),coefficients in groups.items():
        edges=pairs(rows)
        vector=[0]*(1<<len(edges))
        for pos,c in coefficients.items():
            vector[sum(1<<edges.index(e) for e in pos)]+=4*c
        # Möbius expansion in ordinary edge monomials.
        for k in range(len(edges)):
            for mask in range(len(vector)):
                if mask>>k&1: vector[mask]-=vector[mask^(1<<k)]
        for mask,c in enumerate(vector):
            if not c:continue
            base=[e for i,e in enumerate(edges) if mask>>i&1]
            # Enumerate physical rows by name. Symmetry of random row
            # placements makes any fixed extension to all n row names valid.
            for new in product(range(-1,n),repeat=len(slacks)):
                scale=c; rr=list(rows); ee=list(base)
                for anchor,r in zip(slacks,new):
                    if r<0:
                        assert scale%2==0
                        scale//=2
                    elif r==rows[anchor]:
                        scale=0
                        break
                    else:
                        scale=-scale
                        ee.append((anchor,len(rr)))
                        rr.append(r)
                if scale:coordinates[basis(rr,ee)]+=scale
    bad=sum(bool(v) for v in coordinates.values())
    print(n,dict(count),'coordinates',len(coordinates),'nonzero',bad)
    return bad
def main():
    for n,name in [(6,'six-of-six'),(7,'six-of-seven')]:
        doc=json.loads(gzip.open(HERE/(name+'.json.gz'),'rt').read())
        assert verify(n,doc)==0
        # Negative control. Increase one degree-deficit multiplier.
        doc['terms'][0][3]=str(1+int(doc['terms'][0][3]))
        assert verify(n,doc)>0
if __name__=='__main__':main()
