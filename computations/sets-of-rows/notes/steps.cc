// The quotients q_{m+1}/q_m of Section 9 for the trees of "Rows without conflicts", Theorem 8.3, and for unions
// of N copies of the last tree. Here q_m = E C(u,m) / C(n,m).
// Usage: steps CHAIN LEVELS LENGTH SCALE [N].  The trees of the paper have CHAIN = 17.
//   steps 17 4 9048 1         all m for the trees with k = 0,...,4
//   steps 17 5 3000 1         n-m <= 2999 for k = 5
//   steps 17 5 200 1 N        N copies of the tree with k = 5, n-m < 200
// The program computes the coefficients of E w^(n-u) (1+w)^u; that of w^(n-m) is E C(u,m). It works in long double,
// with sums and products of positive numbers only. SCALE replaces w by SCALE*w, against overflow.
#include <bits/stdc++.h>
using namespace std; typedef long double D; typedef vector<D> P; size_t L; D tilt;
P mul(const P&a,const P&b){P r(min(L,a.size()+b.size()-1),0);
 #pragma omp parallel for schedule(dynamic,64)
 for(size_t k=0;k<r.size();k++){D s=0;size_t lo=k>=b.size()?k-b.size()+1:0,hi=min(k,a.size()-1);for(size_t i=lo;i<=hi;i++)s+=a[i]*b[k-i];r[k]=s;}return r;}
P add(D x,const P&a,D y,const P&b){P r(max(a.size(),b.size()),0);for(size_t i=0;i<a.size();i++)r[i]+=x*a[i];for(size_t i=0;i<b.size();i++)r[i]+=y*b[i];return r;}
P fr(const P&a){P r=a;if(r.size()<L)r.push_back(0);for(size_t i=r.size()-1;i>0;i--)r[i]+=tilt*a[i-1];return r;} // (1+w)a
P nf(const P&a){P r(min(L,a.size()+1),0);for(size_t i=1;i<r.size();i++)r[i]=tilt*a[i-1];return r;}
struct G{P N,X0,X1;long n;};
P own(const G&g){return add(1,fr(g.X0),1,nf(g.X1));}
void sc(G&g){D m=0;for(D x:g.N)m=max(m,x);D lo=1e4000L;for(D x:g.N)if(x>0)lo=min(lo,x);D s=1/sqrtl(m)/sqrtl(lo);for(P*p:{&g.N,&g.X0,&g.X1})for(D&x:*p)x*=s;}
G chain(const G&g){P o=own(g);G r{add(.5,fr(g.N),.5,o),add(.5,o,0,o),nf(g.N),g.n+1};for(D&x:r.X1)x*=.5;return r;}
G step(const G&g){P nn=mul(g.N,g.N),oo=mul(own(g),g.N);G r{add(.25,fr(nn),.75,oo),add(.75,oo,0,oo),nf(nn),0};for(D&x:r.X1)x*=.25;sc(r);
 G t{mul(r.N,r.N),mul(r.X0,r.X0),add(2,mul(r.X0,r.X1),1,mul(r.X1,r.X1)),2*(1+2*g.n)};sc(t);return t;}
int main(int c,char**v){int ch=atoi(v[1]),K=atoi(v[2]);L=atol(v[3]);tilt=atof(v[4]);int N=c>5?atoi(v[5]):1;
 G g{{1},{1},{0},0};for(int i=0;i<ch;i++)g=chain(g);
 for(int k=0;k<=K;k++){if(k)g=step(g);G h=chain(g);P A=mul(own(h),h.N);long n=1+2*h.n;
  if(N>1){if(k<K)continue;D c0=A[0];for(D&x:A)x/=c0;P B=A;for(int q=1;q<N;q++)B=mul(B,A);A=B;n*=N;}
  auto rat=[&](long d){return A[d-1]/A[d]*tilt*((D)(n-d+1)/d);}; // q_{n-d+1}/q_{n-d}
  long lo=-1,hi=-1;D mn=9;long at=0,bad=0;for(long d=1;d<=min((long)A.size()-1,n);d++){if(!(A[d]>0)||!(A[d-1]>0)||isinf(A[d])){bad++;continue;}D r=rat(d);if(d>1&&r<.5L*(1-1e-12L)){if(lo<0)lo=d;hi=d;}if(d>1&&r<mn){mn=r;at=d;}}
  printf("k=%d N=%d n=%ld: smallest quotient %.6Lf at n-m=%ld; ",k,N,n,mn,at);if(lo<0)printf("no quotient below 1/2");else{long cnt=0;for(long d=lo;d<=hi;d++)cnt+=rat(d)<.5L*(1-1e-12L);printf("below 1/2 for n-m=%ld to %ld (%ld values)",lo,hi,cnt);}printf("; computed for n-m<=%zu, %ld values lost\n",A.size()-1,bad);fflush(stdout);}
}
