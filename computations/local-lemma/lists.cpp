// exact minimum of proper list colourings: n vertices, lists of 4, colour degree <=2. One class = one connected induced piece.
#include <bits/stdc++.h>
using namespace std;int n;int adj[8];vector<int>C;int cap[8];vector<int>cur;long best;long leaves;vector<int>bestc;
bool okset(int s){for(int v=0;v<n;v++)if(s>>v&1&&__builtin_popcount(adj[v]&s)>2)return 0;return 1;}
bool conn(int s){int r=s&-s,o=0;while(r!=o){o=r;for(int v=0;v<n;v++)if(r>>v&1)r|=adj[v]&s;}return r==s;}
int L[8][4];
long cnt(int v,int*ch){if(v==n)return 1;long t=0;for(int i=0;i<4;i++){int c=L[v][i];bool ok=1;for(int w=0;w<v&&ok;w++)if((adj[v]>>w&1)&&ch[w]==c)ok=0;if(ok){ch[v]=c;t+=cnt(v+1,ch);}}return t;}
void rec(size_t i){int v=0;while(v<n&&!cap[v])v++;
 if(v==n){for(size_t a=0;a<cur.size();a++)for(size_t b=0;b<a;b++)if(!(cur[a]&cur[b])){bool e=0;for(int x=0;x<n;x++)if(cur[a]>>x&1&&(adj[x]&cur[b]))e=1;if(e&&okset(cur[a]|cur[b]))return;}
  leaves++;int k[8]={};for(size_t a=0;a<cur.size();a++)for(int x=0;x<n;x++)if(cur[a]>>x&1)L[x][k[x]++]=a;int ch[8];long z=cnt(0,ch);if(z<best){best=z;bestc=cur;}return;}
 for(;i<C.size();i++){int s=C[i];if((s&-s)>(1<<v))return;if(!(s>>v&1))continue;bool ok=1;for(int x=0;x<n;x++)if(s>>x&1&&!cap[x])ok=0;if(!ok)continue;
  for(int x=0;x<n;x++)cap[x]-=s>>x&1;cur.push_back(s);rec(i);cur.pop_back();for(int x=0;x<n;x++)cap[x]+=s>>x&1;}}
int main(int c,char**a){n=atoi(a[1]);vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=0;j<i;j++)E.push_back({i,j});int m=E.size();
 vector<char>seen(1<<m,0);vector<int>p(n);map<long,int>vals;long gb=1e18,gl=0;int graphs=0;vector<int>gc;int gg=0;
 vector<vector<int>>perm;iota(p.begin(),p.end(),0);int id[8][8];for(int e=0;e<m;e++)id[E[e].first][E[e].second]=id[E[e].second][E[e].first]=e;
 do{vector<int>q(m);for(int e=0;e<m;e++)q[e]=id[p[E[e].first]][p[E[e].second]];perm.push_back(q);}while(next_permutation(p.begin(),p.end()));
 for(int g=(1<<m)-1;g>=0;g--){if(seen[g])continue;for(auto&q:perm){int h=0;for(int e=0;e<m;e++)if(g>>e&1)h|=1<<q[e];seen[h]=1;}
  for(int i=0;i<n;i++)adj[i]=0;for(int e=0;e<m;e++)if(g>>e&1){adj[E[e].first]|=1<<E[e].second;adj[E[e].second]|=1<<E[e].first;}
  graphs++;C.clear();for(int s=1;s<1<<n;s++)if(okset(s)&&conn(s))C.push_back(s);sort(C.begin(),C.end(),[](int x,int y){int a=x&-x,b=y&-y;return a!=b?a<b:x>y;});
  for(int i=0;i<n;i++)cap[i]=4;best=1e18;leaves=0;rec(0);gl+=leaves;vals[best]++;if(best<gb){gb=best;gc=bestc;gg=g;}}
 printf("n=%d graphs %d families %ld minimum %ld  2^(n+1)=%d  24^(n/3)=%.2f\n edges:",n,graphs,gl,gb,2<<n,pow(24,n/3.));for(int e=0;e<m;e++)if(gg>>e&1)printf(" %d%d",E[e].second,E[e].first);printf("\n colour classes:");for(int s:gc){printf(" ");for(int x=0;x<n;x++)if(s>>x&1)printf("%d",x);}puts("");}
