# Second check of compact_n.json: write the claim in exact patterns x_H on n labels (own classes), read off the remaining weights, look at the signs;
# then compare the finished identity in the coordinates t_F with second_check.difference.
import sys,itertools
from fractions import Fraction as F
from second_check import *
d=load(sys.argv[1]); n=d['rows']; den=int(d['denominator']); cl=Classes(n); assert F(d['goal'])==F(2,2**n)
four=4; rest={}; steps=[0]; SC=4*2**n
def x(rows,edges,c): k=pattern_class(cl,rows,edges); rest[k]=rest.get(k,F(0))+c if not isinstance(c,int) else rest.get(k,0)+c
def ext(rows,edges,j):           # exact pattern + one more label in row j, all possibilities
    L=len(rows); o=[i for i in range(L) if rows[i]!=j]
    for k in range(1<<len(o)):
        z=[o[i] for i in range(len(o)) if k>>i&1]; yield rows+[j],edges+[(i,L) for i in z],z
def check(rows,edges):
    es={tuple(sorted(e)) for e in edges}; assert len(es)==len(edges) and all(0<=a<b<len(rows) and rows[a]!=rows[b] for a,b in es)
    assert set(rows)==set(range(len(set(rows)))); return list(rows),[tuple(sorted(e)) for e in edges]
def slack(rows,edges,sl,c):      # c * E[1(pattern) prod (1/2 - m)] as exact patterns on n labels, half taken in row 0
    if not sl: x(rows,edges,-c); return
    v,rs=sl[0],sl[1:]; used=len(set(rows)); assert c%2==0
    for R,E,z in ext(rows,edges,0): slack(R,E,rs,c//2)
    for j in range(used+1):
        mult=1 if j<used else n-used
        if j==rows[v] or not mult: continue
        for R,E,z in ext(rows,edges,j):
            if v in z: slack(R,E,rs,-c*mult)
seen=set(); num=[0,0,0]; least=None
for rows,edges,sl,c in d['slack_terms']:
    rows,edges=check(rows,edges); c=int(c); assert c>0 and 1<=len(sl)<=2 and len(rows)+len(sl)==n and all(0<=i<len(rows) for i in sl)
    num[len(sl)]+=1; slack(rows,edges,sl,c*SC)
for rows,edges,j,c in d['row_identities']:
    rows,edges=check(rows,edges); assert len(rows)==n-1 and 0<j<=len(set(rows)) and j<n
    for R,E,z in ext(rows,edges,j): x(R,E,-int(c)*SC)
    for R,E,z in ext(rows,edges,0): x(R,E,int(c)*SC)
x(list(range(n)),[],den*SC)      # P(no conflict)
log('slack terms',num[1:],'row identities',len(d['row_identities']))
# the constant 2/2^n = sum of all patterns of one row type; the file must say or imply which
size={}
for p,t in cl.types.items():
    s={}
    for m in range(len(t.orb)): s[t.orb[m]]=s.get(t.orb[m],0)+1
    size[p]=s
good=[]
for p in cl.types:
    r=dict(rest)
    for k,c in size[p].items(): r[p,k]=r.get((p,k),0)-c*den*SC*2//2**n
    if all(v>=0 for v in r.values()): good.append(p); keep=r
log('row types for the constant that leave only weights >= 0:',good)
if good:
    p=good[-1]; pos=[v for v in keep.values() if v>0]; log('patterns with a positive weight',len(pos),'of',sum(len(t.rep) for t in cl.types.values()),'least',min(pos)/(den*SC))
    ring=ring_classes(n,cl); log('ring patterns',len(ring),'with weight',sum(1 for k in ring if keep.get(k,0)),'; others without weight',sum(1 for q,t in cl.types.items() for k in range(len(t.rep)) if (q,k) not in ring and not keep.get((q,k),0)))
    # full identity in t_F: x_class = sum over labelled patterns, so the weight belongs to every labelled pattern of the class once -> give it to a representative
    T=[]
    for (q,k),v in keep.items():
        if v:
            t=cl.types[q]; m=t.rep[k]; T.append([t.rows,[t.pairs[i] for i in range(len(t.pairs)) if m>>i&1],[],v])
    full={'rows':n,'goal':d['goal'],'denominator':den*SC,'terms':T+[[a,b,c,int(e)*SC] for a,b,c,e in d['slack_terms']]}
    D=difference(full,cl); log('comparison in t_F: nonzero differences',sum(1 for v in D.values() if v))
