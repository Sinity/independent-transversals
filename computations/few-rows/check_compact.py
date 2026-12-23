"""python check_compact.py FILE : exact check of a certificate of compact.py, the way a proof checker can do it.  Integers only.
Table: extensions of every pattern on k labels by one label.  x_H = probability of the exact pattern H on n labels, mean over the orders of the rows.
  row identity (H,j):  sum over extensions in row j  -  sum over extensions in row 0  =  0
  slack at x:          1/2 (extensions in row 0)  -  sum over rows j of (extensions in row j in conflict with x)
Then P - 2/2^n - (all terms) = sum rest_H x_H, and rest_H >= 0 is the only thing to see."""
import sys,json,time; from core import *
J=json.load(open(sys.argv[1])); n=J['rows']; den=int(J['denominator']); T=time.time(); cl={}
def tab(k):
    if k not in cl:
        cl[k]={}; c=0
        for rows in patt(k,n): u,inv=np.unique(table(rows),return_inverse=True); cl[k][rows]=(inv+c); c+=len(u)
        cl[k]['n']=c
    return cl[k]
def cid(rows,b): pr,perm=normal(rows); return tab(len(rows))[pr][movebits(b,pairs(rows),pairs(pr),perm)]
ops=0
def ext(rows,E,j):
    """classes of the extensions by a label in row j, and for each the set of labels in conflict with it (bit mask over the labels)"""
    P0=pairs(rows); b=sum(1<<P0.index(tuple(e)) for e in E); r=rows+(j,); new=pairs(r)[len(P0):]; z=np.arange(1<<len(new),dtype=np.int64); m=np.zeros_like(z)
    for i,(x,_) in enumerate(new): m|=((z>>i)&1)<<x
    return cid(r,(z<<len(P0))|b).tolist(),m.tolist()
N=tab(n)['n']; rest=[0]*N; four=4*den                   # everything in units 1/(4 den)
rows=tuple(range(n)); rest[int(cid(rows,np.array([0]))[0])]+=four
for c in tab(n)[tuple([0]*n)].tolist(): rest[c]-=four*2//2**n
assert four*2%2**n==0
reps={k:{} for k in (n-1,)}                             # a labelled representative of each class on n-1 labels
for r in patt(n-1,n):
    for c,b in zip(*[a.tolist() for a in np.unique(tab(n-1)[r],return_index=True)]): reps[n-1][c]=(r,b)
one={}                                                  # terms with one factor, on n-1 labels: (rows, conflicts, x) -> weight in units 1/(4 den)
def add1(rows,E,x,w): k=(rows,tuple(sorted(map(tuple,E))),x); one[k]=one.get(k,0)+w
for rows_,E,S,w in J['slack_terms']:
    rows_=tuple(rows_); w=int(w); assert w>0 and len(rows_)+len(S)==n and len(S) in(1,2)
    if len(S)==1: add1(rows_,E,S[0],4*w); continue
    x,y=S; used=max(rows_)+1                            # expand the factor at y by one label; the factor at x stays
    for j in range(min(used+1,n)):
        r=rows_+(j,); new=[p for p in pairs(r) if p[1]==len(rows_)]; mult=n-used if j==used else 1
        for z in range(1<<len(new)):
            C=[p for i,p in enumerate(new) if z>>i&1]; c=(2 if j==0 else 0)-(4*mult if (y,len(rows_)) in C else 0)
            if c: add1(r,list(map(tuple,E))+C,x,w*c); ops+=1
t1=len(one)
# grouped by the pattern H on n-1 labels: its extension by a label in row j with conflict set z gets the coefficient base[j] + sum over x in z of mult_j w_x
G={}
for (r,E,x),w in one.items(): assert w%2==0; G.setdefault((r,E),({},{}))[0][x]=w
for r,E,j,w in J['row_identities']:
    q=G.setdefault((tuple(r),tuple(sorted(map(tuple,E)))),({},{}))[1]; q[j]=q.get(j,0)-4*int(w); q[0]=q.get(0,0)+4*int(w)
for (r,E),(W,base) in G.items():
    used=max(r)+1
    for j in range(used+1):
        mult=n-used if j==used else 1
        if mult<=0: continue
        b0=base.get(j,0)-(sum(W.values())//2 if j==0 else 0); act=[(1<<x,w*mult) for x,w in W.items() if r[x]!=j]
        if not b0 and not act: continue
        c,m=ext(r,E,j); ops+=len(c)
        for a,q in zip(c,m): rest[a]+=b0+sum(w for x,w in act if q&x)
print('n',n,'slack terms',len(J['slack_terms']),'one-factor terms after expansion',t1,'row identities',len(J['row_identities']),'steps',ops,'patterns',N,'zero',rest.count(0),'negative',sum(a<0 for a in rest),'VALID' if min(rest)>=0 else 'FAILS','%.0f s'%(time.time()-T))
if len(sys.argv)>2:      # write the certificate with all pattern weights, in the format of full_<n>.json
    out=[[t[0],t[1],t[2],str(4*int(t[3]))] for t in J['slack_terms']]; name={}
    for r in patt(n,n):
        cls,first=np.unique(tab(n)[r],return_index=True); tot=np.bincount(tab(n)[r],minlength=N)
        for c,b in zip(cls.tolist(),first.tolist()): name[c]=(r,b,int(tot[c]))
    for c,a in enumerate(rest):
        if a: r,b,_=name[c]; out.append([list(r),[p for i,p in enumerate(pairs(r)) if b>>i&1],[],str(a)])
    json.dump(dict(rows=n,goal=J['goal'],denominator=str(four),terms=out),open(sys.argv[2],'w'),separators=(',',':'))
