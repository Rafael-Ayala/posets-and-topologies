// Direct counts on at most 20 labels, or rows c z0 z1 z2 z3 z4 z5 on stdin.
// Each block consists of interchangeable labels. Counts are bounded by
// 3^binom(20,2) a priori, and more sharply by 20! * 2^190 < 2^256
// by ordering the labels compatibly and choosing a subset of forward pairs.
#include <algorithm>
#include <array>
#include <cassert>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Z=boost::multiprecision::uint256_t;
constexpr int lim=20;
using Bits=uint32_t;
static uint64_t C[lim+1][lim+1];
struct Blocks {
    int n=0;
    array<unsigned char,lim> sz{};
    array<Bits,lim> out{};
    bool arc(int i,int j)const {return (out[i]>>j)&1u;}
    int add(int w){assert(n<lim && w>0);sz[n]=w;return n++;}
    void link(int i,int j){assert(i!=j);out[i]|=1u<<j;}
    Blocks restrictTo(Bits mask)const {
        Blocks b;
        int map[lim];
        for(int i=0;i<n;++i)if(mask>>i&1)map[i]=b.add(sz[i]);
        for(int i=0;i<n;++i)if(mask>>i&1)
          for(int j=0;j<n;++j)if((mask>>j&1) && arc(i,j))b.link(map[i],map[j]);
        return b;
    }
    // A lossless serialization in a degree order. A tie may cost time.
    string encode(bool dual)const {
        vector<pair<int,int>> order;
        for(int i=0;i<n;++i){
            int up=0,down=0;
            for(int j=0;j<n;++j){
                up+=arc(i,j)*sz[j];down+=arc(j,i)*sz[j];
            }
            if(dual)swap(up,down);
            order.push_back({(sz[i]*21+up)*21+down,i});
        }
        sort(order.begin(),order.end());
        string key;
        key.push_back(n);
        for(auto [_,i]:order){
            key.push_back(sz[i]);
            unsigned w=0;
            for(auto item:order){int j=item.second;w=2*w+(dual?arc(j,i):arc(i,j));}
            key.push_back(w&255);
            if(n>8)key.push_back((w>>8)&255);
            if(n>16)key.push_back(w>>16);
        }
        return key;
    }
};
static unordered_map<string,Z> memo;
static Z countOrders(const Blocks&);
struct Split {
    const Blocks& g;
    int pivot;
    int parent[lim]{},kind[lim]{};
    Blocks child;
    bool from(int i)const {return i==pivot||g.arc(pivot,i);}
    bool into(int i)const {return i==pivot||g.arc(i,pivot);}
    void append(int i,int sign,int w){
        if(!w)return;
        int p=child.add(w);
        parent[p]=i;kind[p]=sign;
    }
    // A block is split into the points below, beside and above the pivot.
    // Keep only optional comparisons. Triangles with the pivot fix the rest.
    Z enumerate(int i){
        if(i==g.n){
            child.out.fill(0);
            for(int a=0;a<child.n;++a)for(int b=0;b<child.n;++b){
                int u=parent[a],v=parent[b],s=kind[a],t=kind[b];
                if(a==b || (u!=v && !g.arc(u,v)))continue;
                if(s<0 && t>0)continue;
                if(s>0 && from(v) && t<=0)continue;
                if(t<0 && into(u) && s>=0)continue;
                child.link(a,b);
            }
            return countOrders(child);
        }
        Z total=0;
        int w=g.sz[i]-(i==pivot),old=child.n;
        for(int d=0;d<=(into(i)?w:0);++d)
          for(int u=0;u<=(from(i)?w-d:0);++u){
            append(i,-1,d);append(i,0,w-d-u);append(i,1,u);
            total+=C[w][d]*C[w-d][u]*enumerate(i+1);
            child.n=old;
          }
        return total;
    }
};
static Z countOrders(const Blocks& b){
    if(!b.n || (b.n==1 && b.sz[0]==1))return 1;
    // Two blocks of singleton vertices joined by an arc which is in no
    // triangle contribute an independent binary choice.
    array<Bits,lim> near=b.out;
    for(int i=0;i<b.n;++i)for(int j=0;j<b.n;++j)if(b.arc(i,j))near[j]|=1u<<i;
    Blocks trimmed=b;
    int loose=0;
    for(int i=0;i<b.n;++i)if(b.sz[i]==1)
      for(int j=0;j<b.n;++j)if(b.sz[j]==1 && b.arc(i,j) && !(near[i]&near[j])){
        ++loose;trimmed.out[i]&=~(1u<<j);
      }
    if(loose)return countOrders(trimmed)<<loose;
    Bits seen=1,examine=1,all=(1u<<b.n)-1;
    while(examine){
        int i=__builtin_ctz(examine);
        examine=(examine&(examine-1))|(near[i]&~seen);
        seen|=near[i];
    }
    if(seen!=all)return countOrders(b.restrictTo(seen))*countOrders(b.restrictTo(all^seen));
    auto key=min(b.encode(false),b.encode(true));
    auto hit=memo.find(key);
    if(hit!=memo.end())return hit->second;
    int best=0;unsigned smallest=~0u;
    for(int i=0;i<b.n;++i){
        unsigned branches=b.sz[i]*(b.sz[i]+1)/2;
        for(int j=0;j<b.n;++j)if(near[i]>>j&1)branches*=b.sz[j]+1;
        if(branches<smallest)best=i,smallest=branches;
    }
    Split split{b,best};
    Z answer=split.enumerate(0);
    if(memo.size()<5000000)memo.emplace(std::move(key),answer);
    return answer;
}
static int streamRows(){
    int v[7];
    while(cin>>v[0]){
        Blocks g;
        int block[7],n=0;
        for(int i=0;i<7;++i){
            if(i && !(cin>>v[i]))return 2;
            if(v[i]<0 || v[i]>lim)return 2;
            n+=v[i];
            if(n>lim)return 2;
            block[i]=v[i]?g.add(v[i]):-1;
            cout<<v[i]<<'\t';
        }
        // In the coordinates of the paper every center-to-rim arc is
        // optional, as are the arcs from an even rim class to its neighbors.
        for(int i=1;i<=6;++i)if(v[i]){
            if(v[0])g.link(0,block[i]);
            if(i%2)for(int j:{1+i%6,1+(i+4)%6})
                if(v[j])g.link(block[i],block[j]);
        }
        Z w=0;
        vector<Z> upper(v[0],0),lower(v[0],0);
        if(!v[0])w=countOrders(g);
        else{
            Split x{g,0};
            int z=v[0]-1;
            for(int d=0;d<=z;++d)for(int u=0;u<=z-d;++u){
                x.child.n=0;
                x.append(0,-1,d);x.append(0,0,z-d-u);x.append(0,1,u);
                Z part=x.enumerate(1)*C[z][d]*C[z-d][u];
                upper[u]+=part;lower[d]+=part;w+=part;
            }
        }
        cout<<w;
        for(const auto& vec:{upper,lower}){
            cout<<'\t';
            if(vec.empty())cout<<'-';
            for(size_t i=0;i<vec.size();++i)cout<<(i?",":"")<<vec[i];
        }
        cout<<'\n';
    }
    return cin.eof()?0:2;
}
int main(int argc,char**argv){
    int end=argc>1?atoi(argv[1]):16;
    if(end<0||end>lim)return 2;
    for(int n=0;n<=lim;++n){
        C[n][0]=C[n][n]=1;
        for(int j=1;j<n;++j)C[n][j]=C[n-1][j]+C[n-1][j-1];
    }
    if(argc>1 && string(argv[1])=="--rows")return streamRows();
    for(int n=0;n<=end;++n){
        Blocks b;
        if(n)b.add(n);
        cout<<n<<' '<<countOrders(b)<<endl;
    }
}
