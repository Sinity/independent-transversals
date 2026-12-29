// Integer generator for FewRows.Eight.PatternChecker. OpenAI Codex under
// Sinity's direction. Build via eight.py with the specified verify.cpp.
// Reuse its exact canonical labeling (including tie order), not its arithmetic.
#include "label.hpp"
#include <fstream>
#include <iomanip>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>

constexpr Key single(int k){return ((Key(1)<<bit(0,k))-1)<<32;}
constexpr int cap=1<<24;
int pack(int a,int b=0){return !b||a<=b ? a+8*b : b+8*a;}
int edge(int i,int j){return min(i,j)*8+max(i,j);}
Order idOrder{0,1,2,3,4,5,6,7};
int oct(const Order& p,int k){
    int r=0;
    for(int i=0;i<k;i++){assert(0<=p[i]&&p[i]<8);r|=p[i]<<(3*i);}
    return r;
}
int digit(int u,int i){return (u>>(3*i))&7;}
Key pairCode(const Graph& g){
    Key u=0;
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++)
        u|=(Key(g.near[j]>>i&1)|(Key(g.row[j]>>i&1)<<32))<<bit(i,j);
    return u;
}
Order rowIds(const Graph& g){
    int q=0;
    Order r{};
    for(int i=0;i<g.n;i++){
        int a=countr_zero(g.row[i]);
        r[i]=(a==i?q++:r[a]);
    }
    return r;
}
Graph reorder(const Graph& g,const Order& to){
    Graph h(g.n);
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++)
        h.put(to[i],to[j],(g.near[j]>>i&1)+2*(g.row[j]>>i&1));
    return h;
}

// Reorder Label.best (only above six slots) so that few relabelings suffice.
// Keep rows contiguous, largest first. Tie breaks are on canonical indices.
// The six equality tests override the ordering, never the coefficients.
const char* tests[]={
    "321120921047069974642880","321120957075866993606848",
    "172366376625569917878304","172366376625707895808128",
    "342703611401927957422112","515369747617316153073792"
};
map<Key,Order> forced;
void testOrders(){
    for(auto s:tests){
        Z key=0;
        for(;*s;s++)key=10*key+(*s-'0');
        Graph g(8);
        for(int j=1;j<8;j++)for(int i=0;i<j;i++)
            g.put(i,j,2*(digit(int(key>>56),i)==digit(int(key>>56),j))+
                        int(key>>edge(i,j)&1));
        Label l(g);
        Order p{};
        for(int i=0;i<8;i++)p[l.to[i]]=i;
        assert(forced.emplace(l.best,p).second);
    }
}
Order layout(int k,Key u){
    if(k<7)return idOrder;
    if(k==8&&forced.count(u))return forced.at(u);
    Graph g(k,u);
    Order slots=idOrder, to{}, score{};
    for(int i=0;i<k;i++)for(int j=0;j<k;j++)
        if(g.row[i]>>j&1)score[i]+=popcount(g.near[j]);
    sort(slots.begin(),slots.begin()+k,[&](int i,int j){
        auto rank=[&](int a){
            return tuple(-popcount(g.row[a]),score[a],g.row[a],popcount(g.near[a]),a);
        };
        return rank(i)<rank(j);
    });
    for(int i=0;i<k;i++)to[slots[i]]=i;
    return to;
}

// For staged input use the least canonical slot in an automorphism orbit
// at seven, as in the compact replay. Record an actual permutation witness.
using Autos=array<Order,8>;
const Autos& autos(Key u){
    static unordered_map<Key,Autos> cache;
    auto [it,first]=cache.try_emplace(u);
    auto& a=it->second;
    if(first){
        a.fill(idOrder);
        Graph g(7,u);
        Order p{};
        auto visit=[&](auto&& self,int i,unsigned used)->void{
            if(i==7){
                for(int j=0;j<7;j++)if(p[j]<a[j][j])a[j]=p;
                return;
            }
            for(int j=0;j<7;j++){
                if(used>>j&1 || popcount(g.row[i])!=popcount(g.row[j]) ||
                   popcount(g.near[i])!=popcount(g.near[j]))continue;
                bool ok=true;
                for(int v=0;v<i;v++)if((((g.row[i]>>v)^(g.row[j]>>p[v]))&1)||
                                        (((g.near[i]>>v)^(g.near[j]>>p[v]))&1)){ok=false;break;}
                if(ok){p[i]=j;self(self,i+1,used|(1u<<j));}
            }
        };
        visit(visit,0,0);
    }
    return a;
}

using Id=pair<Key,int>; // pair code and retained marks
struct Raw {
    array<Z,7> weight{}, base{}; // actual checker units, existing bases only
    bool special=false;
    bool empty()const{return weight==array<Z,7>{}&&base==array<Z,7>{};}
};
map<Id,Raw> layers[8];
Z D;
bool staged;
void readInput(){
    string den,s,t,z;
    cin>>den;
    D=integer(den);assert(D>0&&D%128==0);
    if(!staged){
        int a,b;
        cin>>a>>b;
        for(int n=0;n<a+b;n++){
            cin>>s>>t>>z;
            Graph g(s);
            Label l(g);
            // At five keep JSON order. At six verify.cpp requires Label order.
            int k=g.n;
            if(k==6)for(int i=0;i<6;i++)assert(l.to[i]==i);
            Key u=k==5?pairCode(g):l.best;
            if(n<a){
                int mark=k==5?pack(t[0]-'0'+1,t[1]-'0'+1):k==6?t[0]-'0'+1:0;
                int x=t.back()-'0';
                layers[k][{u,mark}].weight[k==7?l.to[x]:x]+=integer(z)<<(8-k);
            }else{
                int j=stoi(t),r=g.reps()[j];
                assert(k==7&&r>=0);
                layers[7][{u,0}].base[rowIds(Graph(7,u))[l.to[r]]]-=integer(z);
            }
        }
        assert(cin&&!(cin>>s));
        return;
    }
    int lines=0;
    while(cin>>s){
        cin>>t;
        Graph g(s);
        int k=g.n;
        if(t=="-")t.clear();
        assert(++lines<65536&&t.size()==size_t(7-k));
        for(char x:t)assert('0'<=x&&x<'0'+k);
        int mark=k==5?pack(t[0]-'0'+1,t[1]-'0'+1):k==6?t[0]-'0'+1:0;
        Label l(g);
        if(k==6)assert(pairCode(g)==l.best);
        Key u=k==7?l.best:pairCode(g);
        auto& r=layers[k][{u,mark}];
        Z scale=1<<(8-k);
        for(int i=0;i<k;i++){
            cin>>z;
            int x=k==7?l.to[i]:i;
            if(k==7)x=autos(u)[x][x];
            r.weight[x]+=scale*integer(z);
        }
        auto reps=g.reps();
        for(int j=0;reps[j]>=0;j++){
            cin>>z;
            int b=k==7?rowIds(Graph(7,u))[l.to[reps[j]]]:j;
            r.base[b]-=(scale/2)*integer(z);
        }
        assert(cin);
    }
    assert(cin.eof());
}

struct BaseData {
    int sel=0;
    Z value=0;
    vector<Key> words;
};
struct GroupData {
    Key edges=0;
    int rows,mark;
    bool special;
    array<Z,7> weight{};
    vector<BaseData> bases;
    GroupData(int k,Id id,const Raw& raw):mark(id.second),special(raw.special){
        auto [u,m]=id;
        Graph g(k,u);
        auto p=layout(k,u);
        auto h=reorder(g,p);
        auto r=rowIds(h);
        rows=oct(r,k);
        int q=1+*max_element(r.begin(),r.begin()+k);
        bases.resize(q+1);
        for(int i=0;i<k;i++){
            weight[p[i]]=raw.weight[i];
            for(int j=0;j<i;j++)if(g.near[i]>>j&1)edges|=Key(1)<<edge(p[i],p[j]);
        }
        auto reps=g.reps();
        Z sum=accumulate(weight.begin(),weight.end(),Z(0));
        assert(sum%2==0);
        bases[q].value=-sum/2;
        for(int j=0;j<q;j++){
            bases[r[p[reps[j]]]].value=raw.base[j];
            bases[q].value-=raw.base[j];
        }
    }
    Z pattern()const{return edges|(Z(rows)<<56);}
};
vector<GroupData> groups[8];
void arrange(int k){
    for(auto& [id,r]:layers[k])if(!r.empty()){
        if(!r.special)for(auto x:r.weight)assert(x>=0);
        groups[k].emplace_back(k,id,r);
    }
    auto& gs=groups[k];
    stable_sort(gs.begin(),gs.end(),[](auto& a,auto& b){
        auto rank=[](auto& t){return tuple(!t.special,t.rows,popcount(t.edges),t.edges,t.mark);};
        return rank(a)<rank(b);
    });
    if(k==7){
        auto it=find_if(gs.begin(),gs.end(),[](auto& g){return !g.special;});
        assert(it!=gs.end()&&!it->rows&&!it->edges&&it->weight[0]>0);
        cout<<"one row first ordinary "<<it-gs.begin()<<" weight "<<decimal(it->weight[0])<<endl;
    }
}

// Each cell accumulates the *two unsigned lanes* of the Lean checker.
// pos is assigned after the run so markedAll can reserve 8*t+x.
struct Cell {
    Z key=0,plus=0,minus=0;
    int pos=-1,sel=-1;
    void add(Z a,Z b){assert(a>=0&&b>=0);plus+=a;minus+=b;}
    void signedAdd(Z x){if(x<0)minus-=x;else plus+=x;}
};
struct Target {
    Order to;
    int rows;
    Key edges;
    Target(int k,Key u):to(layout(k,u)),edges(0){
        auto g=reorder(Graph(k,u),to);
        rows=oct(rowIds(g),k);
        for(int i=1;i<k;i++)for(int j=0;j<i;j++)
            if(g.near[i]>>j&1)edges|=Key(1)<<edge(i,j);
    }
};
struct Level {
    int k; // output size
    string prefix;
    Set skipped; // Zero events have no witness but count in the reference universe.
    vector<Cell> cells;
    unordered_map<Key,int> ids;
    unordered_map<Key,Target> targets;
    unordered_map<Key,int> perm;
    ofstream rel;
    map<int,int> parts;
    int visited=0,events=0,swaps=0,negative=0,anchors=0;
    Z load=0;
    explicit Level(int k):k(k),prefix(to_string(k)),rel(prefix+".rel"){
        if(k==8){
            targets.reserve(1700000);ids.reserve(1700000);cells.reserve(1700000);
            start(0,D);
            start(single(8),-D/128);
        }
    }
    int selector(int rows){
        // A whole row option, including all its hit lists, has one shape.
        if(k!=8)return 0;
        Order counts{};
        for(int i=0;i<8;i++)counts[digit(rows,i)]++;
        sort(counts.rbegin(),counts.rend());
        int tag=0;
        for(int v:counts)tag=10*tag+v;
        return parts.try_emplace(tag,parts.size()).first->second;
    }
    int locate(Key id,int sel,Z key){
        auto [it,first]=ids.try_emplace(id,cells.size());
        if(first){
            cells.emplace_back();
            cells.back().sel=sel;
            cells.back().key=key;
        }
        int i=it->second;
        assert(cells[i].sel==sel&&cells[i].key==key&&i<cap);
        return i;
    }
    void start(Key u,Z v){
        Target t(8,u);
        cells[locate(u,selector(t.rows),Z(t.rows)<<56)].signedAdd(v);
        load+=v<0?-v:v;
    }
    void run(GroupData& g){
        int n=k-1;
        int q=g.bases.size()-1;
        Graph h(k);
        Z total=0;
        for(int j=0;j<n;j++){
            Z v=g.weight[j];total+=v<0?-v:v;
            for(int i=0;i<j;i++)
                h.put(i,j,2*(digit(g.rows,i)==digit(g.rows,j))+(g.edges>>edge(i,j)&1));
        }
        for(int j=0;j<=q;j++){
            auto& b=g.bases[j];
            int src=g.rows|(j<<(3*n));
            b.sel=selector(src);
            load+=((b.value<0?-b.value:b.value)+8*total)*(1<<n);
            int w=j==q?8-q:1;
            // Lean's first eligible slot is the most significant hit digit.
            auto expand=[&](auto&& self,int x,Graph v,Z p,Z m)->void{
                if(x<n){
                    if(digit(g.rows,x)==j){
                        v.put(x,n,2);
                        self(self,x+1,v,p,m);
                    }else{
                        self(self,x+1,v,p,m);
                        v.put(x,n,1);
                        Z a=w*g.weight[x];
                        self(self,x+1,v,p+max(a,Z(0)),m+max(-a,Z(0)));
                    }
                    return;
                }
                visited++;
                if(p==m){
                    if(k==8)skipped.insert(Label(v).best);
                    b.words.push_back(0);
                    return;
                }
                events++;negative+=p<m;
                Label l(v);
                auto& t=targets.try_emplace(l.best,k,l.best).first->second;
                Order to=l.to;
                if(staged&&k==7){
                    auto a=autos(l.best)[to[g.mark-1]];
                    for(int i=0;i<7;i++)to[i]=a[to[i]];
                }
                for(int i=0;i<k;i++)to[i]=t.to[to[i]];
                int marks=0;
                if(k==6){
                    int a=to[g.mark%8-1]+1,b=to[g.mark/8-1]+1;
                    swaps+=a>b;
                    marks=pack(a,b);
                }
                if(k==7)marks=to[g.mark-1]+1;
                Key id=l.best|(Key(marks)<<56);
                Z key=t.edges|(Z(t.rows)<<56)|(Z(marks)<<80);
                int i=locate(id,b.sel,key);
                cells[i].add(p,m);
                int place=oct(to,k);
                Key code=src|(Key(place)<<24);
                auto [it,first]=perm.try_emplace(code,perm.size());
                if(first)rel<<src<<' '<<t.rows<<' '<<place<<'\n';
                assert(it->second<cap);
                // Bit 48 distinguishes a real (0,0) witness from a skipped leaf.
                b.words.push_back((Key(1)<<48)|(Key(it->second)<<24)|i);
            };
            expand(expand,0,h,max(b.value,Z(0)),max(-b.value,Z(0)));
        }
    }
    // c - (incoming expansion) is the original multiplier. A run adds
    // minus the incoming expansion. Only charge groups whose omission
    // would leave a negative coefficient, or those with signed weights.
    void project(){
        for(auto [id,i]:ids){
            Key u=id&((Key(1)<<56)-1);
            int m=id>>56;
            int x=k==6?m/8-1:m-1;
            if(k==7){
                auto p=layout(7,u);
                x=find(p.begin(),p.begin()+7,x)-p.begin();
            }
            assert(0<=x&&x<k);
            auto& r=layers[k][{u,k==6?m%8:0}];
            Z v=cells[i].plus-cells[i].minus;
            if(!staged)r.weight[x]-=v;
            assert(r.weight[x]+v>=0);
            if(v<0)r.special=true;
        }
        for(auto& [id,r]:layers[k])
            if(any_of(r.weight.begin(),r.weight.end(),[](Z x){return x<0;}))r.special=true;
        arrange(k);
        // Link by the actual Lean key, independently of class IDs.
        map<Z,int> byKey;
        for(int i=0;i<int(cells.size());i++)assert(byKey.emplace(cells[i].key,i).second);
        for(auto& g:groups[k]){
            if(!g.special)break;
            for(int x=0;x<k;x++)if(Z v=g.weight[x]){
                Z key=g.pattern()|(Z(pack(x+1,g.mark))<<80);
                auto [it,first]=byKey.try_emplace(key,cells.size());
                if(first)cells.push_back(Cell{key,0,0,-1,0});
                auto& c=cells[it->second];
                assert(c.pos==-1);
                c.pos=8*anchors+x;
                c.signedAdd(v);
                load+=v<0?-v:v;
            }
            anchors++;
        }
    }
    void finish(){
        if(k<8)project();
        int S=max(1,int(parts.size()));
        vector<int> next(S),cnt(S),steps(S);
        next[0]=8*anchors;
        int strict=0;
        Z least=Z(1)<<126;
        ofstream keys(prefix+".keys"),out(prefix+".groups"),meta(prefix+".meta");
        for(auto& c:cells){
            int s=c.sel;
            if(c.pos<0)c.pos=next[s]++;
            assert(c.pos<cap&&c.plus>=c.minus);
            if(c.plus>c.minus){strict++;least=min(least,c.plus-c.minus);}
            cnt[s]++;
            keys<<s<<' '<<c.pos<<' '<<decimal(c.key)<<' '<<decimal(c.plus)<<' '<<decimal(c.minus)<<'\n';
        }
        int special=0;
        for(auto& g:groups[k-1]){
            special+=g.special;
            out<<g.rows<<' '<<g.edges<<' '<<g.mark;
            for(int x=0;x<k-1;x++)out<<' '<<decimal(g.weight[x]);
            for(auto& b:g.bases){
                out<<' '<<b.sel<<' '<<decimal(b.value)<<' '<<hex<<setfill('0');
                for(auto it=b.words.rbegin();it!=b.words.rend();it++){
                    Key word=*it;
                    if(word){
                        auto& c=cells.at(word&(cap-1));
                        assert(c.sel==b.sel);
                        word=(word&((Key(cap)-1)<<24))|c.pos;
                        steps[c.sel]++;
                    }
                    out<<setw(12)<<word;
                }
                out<<dec;
            }
            out<<'\n';
        }
        int bits=1;
        while(load>>bits)++bits;
        meta<<decimal(D)<<' '<<bits<<' '<<S<<' '<<special<<' '<<anchors<<' '<<decimal(load)<<'\n';
        for(int s=0;s<S;s++){
            int shape=0;
            for(auto [tag,id]:parts)if(id==s)shape=tag;
            meta<<s<<' '<<shape<<' '<<cnt[s]<<' '<<next[s]<<' '<<steps[s]<<'\n';
        }
        cout<<"size "<<k<<" groups "<<groups[k-1].size()<<" special "<<special
            <<" lists "<<visited<<" puts "<<events<<" negative "<<negative<<" swaps "<<swaps
            <<" relabels "<<perm.size()<<" selectors "<<S<<" keys "<<cells.size()
            <<" positive "<<strict<<" least "<<decimal(least)<<" bits "<<bits<<endl;
        if(k==8){
            ofstream actual("actual.txt");
            map<Key,int> all(ids.begin(),ids.end());
            for(Key id:skipped)all.try_emplace(id,-1);
            cout<<"zero-only classes "<<all.size()-ids.size()<<endl;
            for(auto [id,i]:all)
                actual<<id<<' '<<(i<0?"0":decimal(cells[i].plus-cells[i].minus))<<'\n';
            actual.close();assert(actual);
            for(auto& [u,p]:forced){
                auto c=cells.at(ids.at(u));
                assert(c.plus>c.minus);
                cout<<"equality "<<decimal(c.key)<<" selector "<<c.sel<<" position "<<c.pos
                    <<" residual "<<decimal(c.plus-c.minus)<<'\n';
            }
        }
        rel.close();keys.close();out.close();meta.close();assert(rel&&keys&&out&&meta);
    }
};
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    staged=argc==2&&string(argv[1])=="staged";
    testOrders();readInput();arrange(5);
    for(int k=6;k<=8;k++){
        Level l(k);
        for(auto& g:groups[k-1])l.run(g);
        l.finish();
    }
}
