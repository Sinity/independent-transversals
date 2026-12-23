// Search for a counterexample to Question 9.5, in floating point: hill climbing on graphs and weights q, n rows of k labels.
// The value is the least relative entropy D(mu || q) minus log(n^n/n!); a positive value would be a counterexample.
// Graphs with slow convergence count as "skipped". Usage: search SEED SECONDS n k [n]; with a last argument n only graphs
// that are not disjoint unions of cliques. Compile: g++ -O2 -std=c++20 question_9_5_search.cpp -o search
#include <bits/stdc++.h>
using namespace std; typedef vector<double> V; mt19937_64 R; double U(){return uniform_real_distribution<>(0,1)(R);}
int n,k,N; typedef vector<char> G;
struct St{V q;G C;};
double uni(const St&s,int x,int y){double a=0;for(int z=0;z<N;z++)if(s.C[x*N+z]||s.C[y*N+z])a+=s.q[z];return a;}
bool feas(const St&s){for(int x=0;x<N;x++)for(int y=0;y<x;y++)if(s.C[x*N+y]&&uni(s,x,y)>1+1e-9)return 0;return 1;}
void setc(St&s,int x,int y,char v){s.C[x*N+y]=s.C[y*N+x]=v;}
void maxi(St&s){vector<pair<int,int>>E;for(int x=0;x<N;x++)for(int y=0;y<x;y++)if(x/k!=y/k&&!s.C[x*N+y])E.push_back({x,y});shuffle(E.begin(),E.end(),R);for(auto&e:E){setc(s,e.first,e.second,1);if(!feas(s))setc(s,e.first,e.second,0);}}
struct Con{vector<int>i;double b;bool eq;};
// I-projection by cyclic scaling
double proj(V&r,vector<Con>&c,int it,double tol,double&err){V p=r,l(c.size(),0);for(int t=0;t<it;t++){err=0;for(size_t a=0;a<c.size();a++){double s=0;for(int j:c[a].i)s+=r[j];if(s<=1e-300){if(c[a].eq&&c[a].b>1e-10){err=1;return 1e9;}continue;}
 double f=log(max(c[a].b,1e-300)/s);double d=f;if(!c[a].eq){double nw=min(0.,l[a]+f);d=nw-l[a];l[a]=nw;}
 if(d!=0){err=max(err,fabs(d)*c[a].b);double e=exp(d);for(int j:c[a].i)r[j]*=e;}}if(err<tol)break;}
 double D=0;for(size_t j=0;j<r.size();j++)if(r[j]>0)D+=r[j]*log(r[j]/p[j]);return D;}
double Eval(const St&s,double&err){vector<vector<int>>T{{}};for(int i=0;i<n;i++){vector<vector<int>>O;for(auto&t:T)for(int x=i*k;x<i*k+k;x++){if(s.q[x]<1e-12)continue;bool ok=1;for(int y:t)ok&=!s.C[x*N+y];if(ok){auto u=t;u.push_back(x);O.push_back(u);}}T=O;}
 V r;vector<Con>c(N);for(int x=0;x<N;x++)c[x]={{},s.q[x],true};for(size_t j=0;j<T.size();j++){double w=1;for(int x:T[j]){w*=s.q[x];c[x].i.push_back(j);}r.push_back(w);}
 vector<Con>d;for(auto&z:c)if(z.b>1e-12)d.push_back(z);double D=proj(r,d,3000,1e-8,err);return D;}
bool clique(const St&s){for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(s.C[a*N+b])for(int c=0;c<N;c++)if(s.C[b*N+c]&&a/k!=c/k&&!s.C[a*N+c])return 0;return 1;}
int skipped=0;
double val(const St&s){double err=0,lf=n*log(n);for(int i=2;i<=n;i++)lf-=log(i);double D=Eval(s,err);if(err>1e-4){skipped++;return -1e3;}return D-lf;}
int main(int c,char**a){R.seed(atoi(a[1]));double L=atof(a[2]);n=atoi(a[3]);k=atoi(a[4]);N=n*k;bool nc=c>5&&a[5][0]=='n';auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double B=-1e9;St bs;int runs=0;while(el()<L){St s;s.q.assign(N,0);s.C.assign(N*N,0);int md=R()%3;for(int i=0;i<n;i++){double t=0;for(int j=0;j<k;j++){double w=md==0?1:md==1?-log(U()):1+R()%3;s.q[i*k+j]=w;t+=w;}for(int j=0;j<k;j++)s.q[i*k+j]/=t;}
  maxi(s);double cur=val(s);runs++;int fail=0;while(fail<150&&el()<L){St z=s;int w=R()%4;if(w<2){int i=R()%n,x=i*k+R()%k,y=i*k+R()%k;double d=z.q[x]*U()*pow(10,-(int)(R()%4));if(R()%8==0)d=z.q[x];z.q[x]-=d;z.q[y]+=d;}
   if(w==2||!feas(z)){vector<pair<int,int>>E;for(int x=0;x<N;x++)for(int y=0;y<x;y++)if(z.C[x*N+y])E.push_back({x,y});shuffle(E.begin(),E.end(),R);int cnt=1+R()%3;for(auto&e:E){if(w==2?cnt--<=0:feas(z))break;setc(z,e.first,e.second,0);}if(!feas(z))continue;}
   if(R()%4)maxi(z);if(nc&&clique(z)){fail++;continue;}double v=val(z);if(v>=cur-1e-12){if(v>cur+1e-7)fail=0;else fail++;cur=v;s=z;}else fail++;}
  if(cur>B&&cur<1e5){B=cur;bs=s;}else if(cur>=1e5){B=cur;bs=s;break;}}
 printf("n=%d k=%d runs=%d skipped=%d largest value minus bound %.6f, disjoint cliques: %d\n",n,k,runs,skipped,B,clique(bs));for(int i=0;i<n;i++){for(int j=0;j<k;j++)printf("%.4f ",bs.q[i*k+j]);printf("| ");}puts("");for(int x=0;x<N;x++)for(int y=0;y<x;y++)if(bs.C[x*N+y])printf("%d-%d ",y,x);puts("");
 puts(B<1e-4?"no violation":"VIOLATION");}
