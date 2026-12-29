// Direct replay for eight weighted rows. No stored basis or discovery matrices.
// Pair order: 01, 02, 12, 03, 13, 23, ... ; 2 means same row, 1 means conflict.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
using namespace std;
using Key = uint64_t;
using Z = __int128;
using Set = unordered_set<Key>;
using Order = array<int,8>;
constexpr int bit(int i,int j) {return j*(j-1)/2+i;} // i<j
Z integer(string s) {
    Z a=0;
    bool neg=s[0]=='-';
    for (size_t j=neg;j<s.size();++j) {
        assert('0'<=s[j] && s[j]<='9');
        a=10*a+(s[j]-'0');
    }
    assert(a<(Z(1)<<68));
    return neg?-a:a;
}
string decimal(Z a) {
    if(a<0)return "-"+decimal(-a);
    if(a<10)return string(1,char('0'+a));
    return decimal(a/10)+decimal(a%10);
}
struct Graph {
    int n;
    unsigned row[8]{}, near[8]{};
    explicit Graph(int size):n(size) {
        for(int i=0;i<8;i++)row[i]=1u<<i;
    }
    void put(int i,int j,int type) {
        if(!type)return;
        assert(type==1 || type==2);
        unsigned* p=type==1 ? near : row;
        p[i]|=1u<<j;
        p[j]|=1u<<i;
    }
    explicit Graph(const string& s):Graph(s.size()==10 ? 5 : s.size()==15 ? 6 : 7) {
        assert(int(s.size())==bit(0,n));
        for(int j=1;j<n;j++)for(int i=0;i<j;i++)put(i,j,s[bit(i,j)]-'0');
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if(row[i]>>j&1)assert(row[i]==row[j]);
    }
    Graph(int size,Key u):Graph(size) {
        for(int j=1;j<n;j++)for(int i=0;i<j;i++)
            put(i,j,((u>>bit(i,j))&1)+2*((u>>(bit(i,j)+32))&1));
    }
    Order reps() const {
        Order r; r.fill(-1);
        int used=0;
        for(int i=0;i<n;i++)if(countr_zero(row[i])==i) r[used++]=i;
        r[used]=-1;
        return r;
    }
    // Every existing row once, then the fresh option. All possible hit lists.
    template<class Fn> void extend(Fn fn) const {
        auto r=reps();
        for(int j=0;;j++) {
            bool fresh=r[j]<0;
            unsigned same=fresh?0:row[r[j]];
            // Iterate subsets in increasing order.
            unsigned avail=((1u<<n)-1)^same, hits=0;
            do {
                Graph h=*this;
                h.n++;
                for(int i=0;i<n;i++)h.put(i,n,(same>>i&1)?2:(hits>>i&1));
                fn(h,r[j],fresh?8-j:1,hits);
                hits=(hits-avail)&avail;
            } while(hits);
            if(fresh)break;
        }
    }
};

// All permutations in equal-colour cells. No quotient by twins. On six
// slots the colour order also specifies which remaining mark is expanded.
struct Label {
    Key best=~Key(0);
    Order to{}, p{};
    explicit Label(const Graph &g) {
        Key colour[8], seed[8];
        for(int i=0;i<g.n;i++) {
            unsigned d=8*(popcount(g.row[i])-1)+popcount(g.near[i]);
            seed[i]=(Key(d+1)*0x9e3779b97f4a7c15ULL)^(Key(1)<<d);
        }
        for(int i=0;i<g.n;i++) {
            colour[i]=seed[i];
            for(int j=0;j<g.n;j++) {
                if(g.row[i]>>j&1)colour[i]+=31*seed[j];
                if(g.near[i]>>j&1)colour[i]+=83*seed[j];
            }
            // Deliberately use a different order at the two final levels.
            if(g.n>=7)colour[i]=~colour[i];
        }
        unsigned allow[8]{};
        for(int i=0;i<g.n;i++){
            int lower=0,upper=0;
            for(int j=0;j<g.n;j++){
                lower+=colour[j]<colour[i];
                upper+=colour[j]<=colour[i];
            }
            for(int t=lower;t<upper;t++)allow[t]|=1u<<i;
        }
        visit(g,allow,0,0,0);
    }
    void visit(const Graph& g,const unsigned* allow,int j,unsigned used,Key u) {
        if(j==g.n) {
            if(u<best){
                best=u;
                for(int k=0;k<j;k++)to[p[k]]=k;
            }
            return;
        }
        for(unsigned b=allow[j]&~used;b;b&=b-1) {
            int v=countr_zero(b);
            p[j]=v;
            Key a=u;
            for(int i=0;i<j;i++) {
                int k=bit(i,j);
                a|=Key((g.row[v]>>p[i])&1)<<(k+32);
                a|=Key((g.near[v]>>p[i])&1)<<k;
            }
            if(a<best)visit(g,allow,j+1,used|(1u<<v),a);
        }
    }
};
using Pair=array<Z,36>;
struct Last {Z c[7]{}, price[8]{};}; // price indexed by least slot, or 7 for fresh
unordered_map<Key,Pair> pairs6;
unordered_map<Key,Last> last;
unordered_map<Key,Z> residual;
void add7(const Graph& g,int slot,Z v) {
    Label L(g);
    auto& h=last[L.best];
    h.c[L.to[slot]]+=v;
    h.price[7]+=v;
}
void slack(const Graph& g,string s,Z v) {
    if(g.n==7){add7(g,s[0]-'0',v);return;}
    if(g.n==6) {
        // Input codes at six are already in the certificate's order.
        pairs6[Label(g).best][6*(s[0]-'0')+(s[1]-'0')]+=v;
        return;
    }
    g.extend([&](const Graph& h,int row,int w,unsigned hits){
        int factor=(row<0)-2*w*int((hits>>(s[2]-'0'))&1);
        if(!factor)return;
        Label l(h);
        int a=l.to[s[0]-'0'], b=l.to[s[1]-'0'];
        pairs6[l.best][6*min(a,b)+max(a,b)]+=factor*v;
    });
}
void ring(int j,int low,Order& ports,Set& seen) {
    if(j==8) {
        Graph g(8);
        for(int i=0;i<8;i++)for(int k=0;k<i;k++) {
            int a=ports[k],b=ports[i];
            if(a/2==b/2)g.put(k,i,2);
            else if((a%2 && b==a+1)||(a==0 && b==15))g.put(k,i,1);
        }
        seen.insert(Label(g).best);
        return;
    }
    for(int i=low;i<16;i++){ports[j]=i;ring(j+1,i,ports,seen);}
}
int main() {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    string den,s,t,z;
    int a,b;
    cin>>den>>a>>b;
    Z D=integer(den);
    assert(D>0 && D%128==0 && a>=0 && b>=0 && a+b<(1<<19));
    int count[4]{};
    Z saturation=0;
    for(int i=0;i<a;i++){
        cin>>s>>t>>z;
        Graph g(s);
        assert(g.n+int(t.size())==8);
        Z v=integer(z);
        assert(v>0);
        if(g.n==6) {
            Label l(g);
            for(int j=0;j<6;j++)assert(l.to[j]==j);
        }
        if(s==string(21,'2'))saturation+=v;
        count[t.size()]++;
        slack(g,t,v);
    }
    assert(saturation>0);
    for(int i=0;i<b;i++){
        int j;
        cin>>s>>j>>z;
        Graph g(s);
        int r=g.reps()[j];
        assert(g.n==7 && r>=0);
        Label l(g);
        int at=7;
        for(int k=0;k<7;k++)if(g.row[r]>>k&1)at=min(at,l.to[k]);
        auto& h=last[l.best];
        h.price[at]+=integer(z);h.price[7]-=integer(z);
    }
    assert(cin && !(cin>>s));
    for(auto& [u,c]:pairs6) {
        Graph g(6,u);
        g.extend([&](const Graph& h,int row,int w,unsigned hits){
            Label l(h);
            auto& out=last[l.best];
            for(int j=0;j<6;j++){
                int f=int(row<0)-2*w*int((hits>>j)&1);
                if(f)for(int i=0;i<=j;i++){
                    Z x=f*c[i*6+j];out.c[l.to[i]]+=x;out.price[7]+=x;
                }
            }
        });
    }
    // Check closure from a single slot. Thus every seven-slot class occurs,
    // even if its contribution is zero. Every eight-slot class will be visited.
    Set layer{0};
    for(int n=1;n<7;n++){
        Set next;
        for(Key u:layer)Graph(n,u).extend([&](const Graph& h,int,int,unsigned){
            next.insert(Label(h).best);
        });
        layer.swap(next);
    }
    assert(layer.size()==41794 && layer.size()==last.size());
    residual.reserve(1700000);
    residual[0]=D;
    residual[((Key(1)<<28)-1)<<32]=-D/128;
    for(Key u:layer){
        auto& h=last.at(u);
        Z hit[128]{};
        for(int e=1;e<128;e++)hit[e]=hit[e&(e-1)]+2*h.c[countr_zero(unsigned(e))];
        Graph(7,u).extend([&](const Graph& child,int row,int w,unsigned hits){
            residual[Label(child).best]+=w*hit[hits]-h.price[row<0?7:row];
        });
    }
    Set seen;
    Order ports;
    ring(0,0,ports,seen);
    assert(seen.size()==535 && residual.size()==1635444);
    Z least=Z(1)<<126;
    for(Key u:seen)assert(residual.at(u)==0);
    for(auto [u,v]:residual)if(!seen.count(u)){
        assert(v>0);
        least=min(least,v);
    }
    cout<<"marks "<<count[1]<<" "<<count[2]<<" "<<count[3]<<", row identities "<<b
        <<"\nring zeros "<<seen.size()<<", positive "<<residual.size()-seen.size()
        <<"\nleast positive numerator "<<decimal(least)<<", saturation "<<decimal(saturation)
        <<", denominator "<<den<<"\n";
}
