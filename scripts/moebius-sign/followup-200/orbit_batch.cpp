// Exact interval audit; store principal ideals only for colour-orbit representatives.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
#include <sys/resource.h>
#include <unistd.h>
#include <fcntl.h>
#include <cstdlib>
using namespace std; using P=vector<int>;
struct Hash{size_t operator()(P const&p)const{size_t h=17;for(int x:p)h=(h^x)*1099511628211ULL;return h;}};
struct Index {
 vector<int> slots; size_t mask; void reserve(size_t n){size_t z=1;while(z<n*2)z*=2;slots.assign(z,-1);mask=z-1;}
 void emplace(P const&p,int i){size_t k=Hash{}(p)&mask;while(slots[k]>=0)k=(k+1)&mask;slots[k]=i;}
 int at(P const&p)const;
};
vector<int> shape,base;vector<P> digits,parts,valid;
int Index::at(P const&p)const{size_t k=Hash{}(p)&mask;while(slots[k]>=0){if(parts[slots[k]]==p)return slots[k];k=(k+1)&mask;}cerr<<"INDEX_MISSING"<<endl;abort();}
void enumerate(int rem,int first,P&p){if(!rem){parts.push_back(p);return;}for(int b:valid[rem])if(b>=first){p.push_back(b);enumerate(rem-b,b,p);p.pop_back();}}
long long rss(){rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_maxrss;}
void guard(){if(rss()>3400000000LL){cerr<<"MEMORY_GUARD "<<rss()<<endl;exit(4);}}
string show(P const&p){string s="[";for(int b:p){if(s.size()>1)s+=",";s+="[";for(int j=0;j<(int)shape.size();j++){if(j)s+=",";s+=to_string(digits[b][j]);}s+="]";}return s+"]";}
void encode(vector<uint8_t>&out,P const&p){int last=0;for(int x:p){unsigned d=x-last;last=x;while(d>=128){out.push_back((d&127)|128);d>>=7;}out.push_back(d);}out.shrink_to_fit();}
template<class F> void decode(vector<uint8_t>const&a,F f){int x=0;unsigned d=0,shift=0;for(unsigned b:a){d|=(b&127)<<shift;if(b&128)shift+=7;else{x+=d;f(x);d=shift=0;}}}
int main(int argc,char**argv){alarm(1100);auto start=chrono::steady_clock::now();int firstcol=getenv("REQ200_FIRST")?stoi(getenv("REQ200_FIRST")):0;int lastcol=getenv("REQ200_LAST")?stoi(getenv("REQ200_LAST")):INT32_MAX;string out=argv[1],mode=argv[2];for(int j=3;j<argc;j++)shape.push_back(stoi(argv[j]));int M=1;for(int x:shape){base.push_back(M);M*=x+1;}digits.resize(M,P(shape.size()));valid.resize(M);for(int a=0;a<M;a++)for(int k=0;k<(int)shape.size();k++)digits[a][k]=a/base[k]%(shape[k]+1);
for(int r=1;r<M;r++)for(int b=1;b<=r;b++){bool ok=true;for(int k=0;k<(int)shape.size();k++)if(digits[b][k]>digits[r][k]){ok=false;break;}if(ok)valid[r].push_back(b);}P p;enumerate(M-1,1,p);sort(parts.begin(),parts.end(),[](P const&a,P const&b){return a.size()!=b.size()?a.size()>b.size():a<b;});int N=parts.size();cerr<<"ENUM "<<N<<" rss "<<rss()<<endl;guard();
Index idx;idx.reserve(N);for(int i=0;i<N;i++)idx.emplace(parts[i],i);
vector<pair<int,int>> gens;for(int a=0;a<(int)shape.size();a++){for(int b=a+1;b<(int)shape.size();b++)if(shape[a]==shape[b]){gens.push_back({a,b});break;}}
vector<P> gm(gens.size(),P(N));for(int g=0;g<(int)gens.size();g++){auto[a,b]=gens[g];P map(M);for(int c=0;c<M;c++)map[c]=c+(digits[c][b]-digits[c][a])*base[a]+(digits[c][a]-digits[c][b])*base[b];for(int i=0;i<N;i++){P q;for(int c:parts[i])q.push_back(map[c]);sort(q.begin(),q.end());gm[g][i]=idx.at(q);}guard();}
// BFS in the permutation group, recording words in the chosen generators.
P ident(shape.size());iota(ident.begin(),ident.end(),0);vector<P> perms{ident},words(1);unordered_map<P,int,Hash> pi;pi[ident]=0;vector<P> transitions;
for(int a=0;a<(int)perms.size();a++){P row;for(int g=0;g<(int)gens.size();g++){auto[x,y]=gens[g];P q=perms[a];swap(q[x],q[y]);auto it=pi.find(q);int b;if(it==pi.end()){b=perms.size();pi[q]=b;perms.push_back(q);P w=words[a];w.push_back(g);words.push_back(w);}else b=it->second;row.push_back(b);}transitions.push_back(row);}
vector<int> rep(N,-1),act(N),weight(N);P reps;for(int i=0;i<N;i++)if(rep[i]<0){reps.push_back(i);P todo{i};rep[i]=i;for(int t=0;t<(int)todo.size();t++){int x=todo[t];for(int g=0;g<(int)gens.size();g++){int y=gm[g][x];if(rep[y]<0){rep[y]=i;act[y]=transitions[act[x]][g];todo.push_back(y);}}}weight[i]=todo.size();}
auto moveid=[&](int x,int a){for(int g:words[a])x=gm[g][x];return x;};
vector<vector<uint8_t>> down(N);vector<uint64_t> offsets(N);vector<uint32_t> lengths(N);uint64_t diskpos=0;
int fd=open((out+".ideals.bin").c_str(),O_CREAT|O_TRUNC|O_RDWR,0600);assert(fd>=0);vector<uint8_t> buffer;
auto visit=[&](int v,auto f){if(lengths[v]){buffer.resize(lengths[v]);size_t n=0;while(n<buffer.size()){ssize_t z=pread(fd,buffer.data()+n,buffer.size()-n,offsets[v]+n);assert(z>0);n+=z;}decode(buffer,f);}else decode(down[v],f);};
vector<int> stamp(N,-1);P d;long long pairs=0,eval=0,bytes=0,badA=0,zeroA=0,badB=0,zeroB=0;string witA="null",witB="null";vector<__int128_t> mu(mode=="all"?N:0);vector<int> localrep(mode=="all"?N:0),localweight(mode=="all"?N:0),localstamp(mode=="all"?N:0,-1);long long maxabs=0;int done=0;vector<long long> bottom(N);ofstream cols(out+".columns.tsv");cols<<"id\torbit\tideal\tbottom_mu\tbad_A\tzero_A\tA_computed\n";
auto record=[&](int u,int v,long long val){return string("{\"u\":")+show(parts[u])+",\"v\":"+show(parts[v])+",\"rank\":"+to_string(parts[u].size()-parts[v].size())+",\"mu\":"+to_string(val)+"}";};
for(int v:reps){d.clear();auto add=[&](int x){if(stamp[x]!=v){stamp[x]=v;d.push_back(x);}};auto const&q=parts[v];for(int k=0;k<(int)q.size();k++){if(k&&q[k]==q[k-1])continue;int c=q[k];for(int a:valid[c]){if(a>c/2)break;int b=c-a;P r=q;r.erase(r.begin()+k);r.push_back(a);r.push_back(b);sort(r.begin(),r.end());int w=idx.at(r);assert(w<v);add(w);visit(rep[w],[&](int h){add(moveid(h,act[w]));});}}
sort(d.begin(),d.end());pairs+=(long long)weight[v]*d.size();eval+=d.size();encode(down[v],d);bytes+=down[v].size();if(down[v].size()>2048){offsets[v]=diskpos;lengths[v]=down[v].size();size_t n=0;while(n<down[v].size()){ssize_t z=pwrite(fd,down[v].data()+n,down[v].size()-n,diskpos+n);assert(z>0);n+=z;}diskpos+=down[v].size();vector<uint8_t>().swap(down[v]);}long long cbad=0,czero=0;
bool fullcol=mode=="all"&&done>=firstcol&&done<lastcol;
if(fullcol){
P stabilizer;for(int a=0;a<(int)words.size();a++)if(moveid(v,a)==v)stabilizer.push_back(a);
P local;
for(int u:d)if(localstamp[u]!=v){local.push_back(u);localweight[u]=0;for(int a:stabilizer){int w=moveid(u,a);if(localstamp[w]!=v){localstamp[w]=v;localrep[w]=u;localweight[u]++;}}mu[u]=-localweight[u];}
mu[v]=1;
for(auto it=local.rbegin();it!=local.rend();++it){int u=*it;assert(mu[u]%localweight[u]==0);__int128_t val=mu[u]/localweight[u];assert(val>=INT64_MIN&&val<=INT64_MAX);long long value=val;maxabs=max(maxabs,llabs(value));bool neg=((parts[u].size()-parts[v].size())%2?-val:val)<0;if(neg){cbad+=localweight[u];if(witA=="null")witA=record(u,v,value);}if(!value)czero+=localweight[u];if(value)visit(rep[u],[&](int h){mu[localrep[moveid(h,act[u])]]-=val*localweight[u];});mu[u]=val;}
bottom[v]=v?((long long)mu[0]):1;badA+=cbad*weight[v];zeroA+=czero*weight[v];
}else{__int128_t total=0;for(int u:d)total+=bottom[rep[u]];__int128_t val=v?-total:1;assert(val>=INT64_MIN&&val<=INT64_MAX);bottom[v]=val;maxabs=max(maxabs,llabs(bottom[v]));}
if(v){bool neg=((parts[0].size()-parts[v].size())%2?-(__int128_t)bottom[v]:bottom[v])<0;if(neg){badB+=weight[v];if(witB=="null")witB=record(0,v,bottom[v]);}if(!bottom[v])zeroB+=weight[v];}
cols<<v<<'\t'<<weight[v]<<'\t'<<d.size()<<'\t'<<bottom[v]<<'\t'<<cbad<<'\t'<<czero<<'\t'<<fullcol<<'\n';
if(++done>=lastcol)break;
if(done%1000==0){guard();if(done%10000==0)cerr<<"COL "<<done<<"/"<<reps.size()<<" pairs "<<pairs<<" bytes "<<bytes<<" bad "<<badA<<","<<badB<<" rss "<<rss()<<endl;}}
close(fd);long long weights=0;for(int i:reps)weights+=weight[i];assert(weights==N);double seconds=chrono::duration<double>(chrono::steady_clock::now()-start).count();ofstream f(out);f<<"{\"shape\":[";for(int k=0;k<(int)shape.size();k++){if(k)f<<',';f<<shape[k];}f<<"],\"mode\":\""<<mode<<"\",\"N\":"<<N<<",\"orbits\":"<<reps.size()<<",\"first_column\":"<<firstcol<<",\"last_column_exclusive\":"<<done<<",\"pairs\":"<<pairs<<",\"evaluated\":"<<eval<<",\"compressed_bytes\":"<<bytes<<",\"badA\":"<<badA<<",\"zeroA\":"<<zeroA<<",\"badB\":"<<badB<<",\"zeroB\":"<<zeroB<<",\"witnessA\":"<<witA<<",\"witnessB\":"<<witB<<",\"max_abs\":"<<maxabs<<",\"seconds\":"<<seconds<<",\"rss\":"<<rss()<<"}\n";cerr<<"DONE "<<out<<" seconds "<<seconds<<" rss "<<rss()<<endl;
}
