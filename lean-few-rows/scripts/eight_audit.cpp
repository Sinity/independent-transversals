// Decode the actual scratch files. No class enumeration or canonicalization.
// Check all packed lookups, both lanes separately and the two projections.
// Run in the directory produced by eight.py. This is a preflight, not Lean.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Z=__int128;
using U=uint64_t;
constexpr int mask=(1<<24)-1;
int digit(int v,int i){return (v>>(3*i))&7;}
Z readZ(istream& f){
    string s;
    f>>s; assert(f&&!s.empty());
    Z z=0;
    for(size_t i=s[0]=='-';i<s.size();i++){
        assert('0'<=s[i]&&s[i]<='9'&&z<(Z(1)<<118));
        z=10*z+(s[i]-'0');
    }
    return s[0]=='-'?-z:z;
}
Z pos(Z x){return max(Z(0),x);}
struct Perm{
    int src,target,to;
    U edges[56]{};
    int image(int d)const{return d?digit(to,d-1)+1:0;}
    void init(int k){
        assert(src>=0&&target>=0&&to>=0&&max({src,target,to})<(1<<(3*k)));
        for(int i=0;i<k;i++){
            int u=digit(to,i);
            assert(u<k);
            for(int j=i+1;j<k;j++){
                int v=digit(to,j);
                assert(v<k&&v!=u);
                assert((digit(src,i)==digit(src,j))==(digit(target,u)==digit(target,v)));
                edges[8*i+j]=U(1)<<(8*min(u,v)+max(u,v));
            }
        }
    }
    Z map(U e,int mark)const{
        int a=image(mark%8),b=image(mark/8);
        if(b&&b<a)swap(a,b);
        Z key=(Z(target)<<56)|(Z(a+8*b)<<80);
        for(;e;e&=e-1){
            int x=__builtin_ctzll(e);
            assert(x<56&&edges[x]);
            key|=edges[x];
        }
        return key;
    }
};
struct Entry{Z key=-1,p=0,q=0;};
struct Group{
    int rows,mark;
    U edges;
    Z w[7]{};
    void read(istream& f,int n){
        f>>rows>>edges>>mark;
        assert(f&&rows>=0&&rows<(1<<(3*n))&&mark>=0&&mark%8<=n&&mark/8<=n);
        assert(n<7||!mark);assert(n<6||mark<8);
        for(int i=0;i<n;i++)w[i]=readZ(f);
    }
};
void audit(int k){
    string prefix=to_string(k);
    ifstream meta(prefix+".meta"),rel(prefix+".rel"),keys(prefix+".keys"),groups(prefix+".groups");
    Z D=readZ(meta);
    int B,S,special,anchors;
    meta>>B>>S>>special>>anchors;
    Z load=readZ(meta),usedLoad=0;
    assert(D>0&&D%128==0&&0<B&&B<127&&load<(Z(1)<<B)&&S>0);
    vector<vector<Entry>> tables(S);
    vector<int> left(S),events(S);
    for(int s=0;s<S;s++){
        int id,shape,n;
        meta>>id>>shape>>left[s]>>n>>events[s];
        assert(meta&&id==s&&0<=n&&n<=mask+1);
        tables[s].resize(n);
    }
    vector<Perm> perms;
    Perm r;
    while(rel>>r.src>>r.target>>r.to){r.init(k);perms.push_back(r);}
    int s,i;
    while(keys>>s>>i){
        auto& e=tables.at(s).at(i);
        assert(e.key<0);
        e.key=readZ(keys);e.p=readZ(keys);e.q=readZ(keys);
        assert(e.key>=0&&e.key<(Z(1)<<96)&&e.p>=e.q&&e.q>=0);
        --left[s];
    }
    auto put=[&](int sel,int j,Z key,Z p,Z q){
        auto& e=tables.at(sel).at(j);
        assert(e.key==key&&e.p>=p&&e.q>=q);
        e.p-=p;e.q-=q;
    };
    if(k==8){
        Z free=0;
        for(int j=0;j<8;j++)free|=Z(j)<<(56+3*j);
        put(0,0,free,D,0);put(1,0,0,0,D/128);
        usedLoad+=D+D/128;
    }else{
        ifstream next(to_string(k+1)+".groups");
        string line;
        for(int t=0;t<anchors;t++){
            getline(next,line);
            istringstream f(line);
            Group g;
            g.read(f,k);
            for(int x=0;x<k;x++)if(Z w=g.w[x]){
                int a=x+1,b=g.mark;
                if(b&&b<a)swap(a,b);
                Z key=g.edges|(Z(g.rows)<<56)|(Z(a+8*b)<<80);
                put(0,8*t+x,key,pos(w),pos(-w));
                usedLoad+=pos(w)+pos(-w);
            }
        }
    }
    string line;
    int n=k-1,t=0,count=0,largest=0;
    while(getline(groups,line)){
        istringstream f(line);
        Group g;
        g.read(f,n);
        Z bal=0,total=0;
        int q=0;
        for(int x=0;x<n;x++){
            assert(t<special||g.w[x]>=0);
            bal+=g.w[x];
            total+=pos(g.w[x])+pos(-g.w[x]);
            q=max(q,1+digit(g.rows,x));
        }
        assert(q<8);
        for(int j=0;j<=q;j++){
            int sel;f>>sel;
            Z b=readZ(f);
            bal+=2*b;usedLoad+=(1<<n)*(pos(b)+pos(-b)+8*total);
            string w;f>>w;
            assert(f&&0<=sel&&sel<S);
            int mult=j==q?8-j:1;
            array<int,7> eligible{};
            int a=0;
            for(int x=0;x<n;x++)if(digit(g.rows,x)!=j)eligible[a++]=x;
            assert(w.size()==size_t(12<<a));
            for(int z=0;z<(1<<a);z++){
                U e=g.edges;
                Z p=pos(b),m=pos(-b);
                for(int h=0;h<a;h++)if(z>>(a-h-1)&1){
                    int x=eligible[h];
                    e|=U(1)<<(8*x+n);
                    p+=mult*pos(g.w[x]);m+=mult*pos(-g.w[x]);
                }
                if(p==m)continue;
                U word=stoull(w.substr(w.size()-12*(z+1),12),nullptr,16);
                auto& perm=perms.at(word>>24);
                assert(perm.src==(g.rows|(j<<(3*n))));
                int slot=word&mask;
                put(sel,slot,perm.map(e,g.mark),p,m);
                largest=max(largest,slot);events[sel]--;count++;
            }
        }
        assert(bal==0&&!(f>>line));t++;
    }
    assert(usedLoad==load);
    for(int j=0;j<S;j++){
        assert(!left[j]&&!events[j]);
        for(auto& e:tables[j])assert(!e.p&&!e.q);
    }
    cout<<"output "<<k<<" groups "<<t<<" verified lookups "<<count<<" max slot "<<largest<<endl;
}
int main(){
    for(int k=6;k<=8;k++)audit(k);
}
