// Exhaust target colour identifications and realization intersections.
#include <algorithm>
#include <array>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Part = array<int,3>;
const int ALL = 1023;
int pc(int m) { return __builtin_popcount((unsigned)m); }
int mask(initializer_list<int> a) { int m=0; for(int i:a)m|=1<<i; return m; }
const array<Part,4> SRC = {{
    {mask({2,3,6}),mask({0,1,7,8}),mask({4,5,9})},
    {mask({0,4,5}),mask({2,6,9}),mask({1,3,7,8})},
    {mask({1,3,9}),mask({0,2,5,7}),mask({4,6,8})},
    {mask({1,3,9}),mask({0,2,4,8}),mask({5,6,7})}
}};
vector<Part> raw_candidates(int k) {
    Part anchor={0,0,0};
    for(int i=0;i<3;i++)for(int j=0;j<3;j++) {
        int a=SRC[k][i]&SRC[0][j]; if(pc(a)>=2)anchor[i]|=a;
    }
    vector<Part> out;
    int free=ALL ^ (anchor[0]|anchor[1]|anchor[2]);
    for(int a=free;;a=(a-1)&free) {
        if(pc(a)+pc(anchor[0])==pc(SRC[k][0])) {
            int rem=free^a;
            for(int b=rem;;b=(b-1)&rem) {
                if(pc(b)+pc(anchor[1])==pc(SRC[k][1]) &&
                   pc(rem^b)+pc(anchor[2])==pc(SRC[k][2]))
                    out.push_back({a|anchor[0],b|anchor[1],(rem^b)|anchor[2]});
                if(!b)break;
            }
        }
        if(!a)break;
    }
    return out;
}
struct Candidate { Part labels, colours; };
bool compatible(const Part &a,const Part &b,int k,int l) {
    for(int i=0;i<3;i++)for(int j=0;j<3;j++) {
        int s=pc(SRC[k][i]&SRC[l][j]),t=pc(a[i]&b[j]);
        if(s>=2 ? t!=s : t>=2)return false;
    }
    return true;
}
int main() {
    array<vector<Part>,4> raw;
    for(int k=1;k<4;k++)raw[k]=raw_candidates(k);
    cout << "raw_candidates "<<raw[1].size()<<" "<<raw[2].size()<<" "<<raw[3].size()<<"\n";
    long long patterns=0, triples=0, repeated=0;
    array<int,10> col{};
    array<int,10> initial_class{};
    for(int j=0;j<3;j++)for(int i=0;i<10;i++)if(SRC[0][j]>>i&1)initial_class[i]=j;
    ofstream out("structural_survivors.txt");
    function<void(int,int)> visit=[&](int n,int nc) {
        if(n<10) {
            for(int c=0;c<=nc;c++) {
                bool ok=true;
                for(int j=0;j<n;j++)if(initial_class[j]==initial_class[n] && col[j]==c)ok=false;
                if(ok){col[n]=c;visit(n+1,max(nc,c+1));}
            }
            return;
        }
        ++patterns;
        auto convert=[&](int m){int c=0;for(int i=0;i<10;i++)if(m>>i&1)c|=1<<col[i];return c;};
        Part p0;for(int i=0;i<3;i++)p0[i]=convert(SRC[0][i]);
        array<vector<Candidate>,4> cand;
        for(int k=1;k<4;k++) {
            set<Part> seen;
            for(Part p:raw[k]) {
                Part q;bool ok=true;
                for(int i=0;i<3;i++){q[i]=convert(p[i]);if(pc(q[i])!=pc(p[i]))ok=false;}
                if(ok && compatible(p0,q,0,k) && seen.insert(q).second)cand[k].push_back({p,q});
            }
        }
        for(auto a:cand[1])for(auto b:cand[2]) {
            if(!compatible(a.colours,b.colours,1,2))continue;
            for(auto c:cand[3]) {
                if(!compatible(a.colours,c.colours,1,3)||!compatible(b.colours,c.colours,2,3))continue;
                ++triples; if(nc<10)++repeated;
                for(int v:col)out<<v<<" ";
                for(auto p:{a.labels,b.labels,c.labels})for(int m:p)out<<m<<" ";
                out<<"\n";
            }
        }
    };
    visit(0,0);
    cout<<"colour_patterns "<<patterns<<"\nstructural_triples "<<triples<<"\nwith_repeated_colours "<<repeated<<"\n";
}
