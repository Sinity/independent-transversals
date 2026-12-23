// The limit of the unions in Section 12, for N -> infinity copies of one tree (k = 0,...,9). Usage: steps_limit 17
// For a number w > 0 let A(w) = E w^(n-u) (1+w)^u and r = w A'(w) / (n A(w)). In the limit r is the share 1 - m/n that
// belongs to w, and q_{m+1}/q_m tends to w (1-r)/r. The program runs through w = e^t, -60 <= t < 3, in steps of 0.002.
// Floating point; this is a numerical result, not a proof.
#include <bits/stdc++.h>
using namespace std; typedef long double D; struct U{D v,d;}; U operator+(U a,U b){return{a.v+b.v,a.d+b.d};} U operator*(U a,U b){return{a.v*b.v,a.v*b.d+a.d*b.v};} U s(D x,U a){return{x*a.v,x*a.d};}
struct G{U N,X0,X1;D n;D lg,dl;}; // true = exp(lg)*..., dl = derivative of lg
U W,W1; U own(const G&g){return W1*g.X0+W*g.X1;}
void nm(G&g){D c=g.N.v,e=g.N.d/c;for(U*p:{&g.N,&g.X0,&g.X1}){D v=p->v/c;p->d=p->d/c-v*e;p->v=v;}g.lg+=logl(c);g.dl+=e;}
G ch(const G&g){U o=own(g);G r{s(.5,W1*g.N+o),s(.5,o),s(.5,W*g.N),g.n+1,g.lg,g.dl};nm(r);return r;}
G st(const G&g){U nn=g.N*g.N,oo=own(g)*g.N;G r{s(.25,W1*nn)+s(.75,oo),s(.75,oo),s(.25,W*nn),0,2*g.lg,2*g.dl};nm(r);G t{r.N*r.N,r.X0*r.X0,s(2,r.X0*r.X1)+r.X1*r.X1,2*(1+2*g.n),2*r.lg,2*r.dl};nm(t);return t;}
int main(int c,char**v){int len=atoi(v[1]);for(int K=0;K<=9;K++){D mind=1,maxd=0,best=9,bd=0;D n=0;for(D lw=-60;lw<3;lw+=.002){D w=expl(lw);W={w,1};W1={1+w,1};G g{{1,0},{1,0},{0,0},0,0,0};for(int i=0;i<len;i++)g=ch(g);for(int k=0;k<K;k++)g=st(g);G h=ch(g);U A=own(h)*h.N;n=1+2*h.n;D dl=w*(A.d/A.v+2*h.dl)/n;D r=w*(1-dl)/dl;if(r<best){best=r;bd=dl;}if(r<.5L-1e-9L){mind=min(mind,dl);maxd=max(maxd,dl);}}
  printf("chain %d k=%d n1=%.0Lf min ratio %.6Lf at 1-m/n=%.4Lg ; fails for 1-m/n in [%.4Lg, %.4Lg]  (times n1: %.3Lf .. %.3Lf)\n",len,K,n,best,bd,mind,maxd,mind*n,maxd*n);}}
