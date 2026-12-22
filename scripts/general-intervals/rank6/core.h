// shared core: groups packed 4 bits per colour, relation spaces, exact LP, realizations, canonical keys
#pragma once
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <mutex>
#include <condition_variable>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <unistd.h>
using namespace std;
typedef unsigned long long u64; typedef long long i64; typedef __int128 i128; typedef unsigned __int128 u128;
static int r_,n_,k_;
[[noreturn]] static void die(const char*s){fprintf(stderr,"FATAL %s\n",s);_exit(3);}
static inline i128 mulc(i128 a,i128 b){i128 c;if(__builtin_mul_overflow(a,b,&c))die("overflow");return c;}
static inline i128 subc(i128 a,i128 b){i128 c;if(__builtin_sub_overflow(a,b,&c))die("overflow");return c;}
static i128 g128(i128 a,i128 b){if(a<0)a=-a;if(b<0)b=-b;while(b){if((a>>63)==0&&(b>>63)==0)return std::gcd((u64)a,(u64)b);i128 t=a%b;a=b;b=t;}return a;}
static inline u64 mix(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
static inline int cnt(u64 g,int c){return (g>>(4*c))&15;}
static inline int gsize(u64 g){g=(g&0x0f0f0f0f0f0f0f0fULL)+((g>>4)&0x0f0f0f0f0f0f0f0fULL);return (g*0x0101010101010101ULL)>>56;}
typedef vector<u64> Fam; typedef array<int,12> Row;
struct Space{int k=0;Row rows[11];
  bool operator==(const Space&o)const{return k==o.k&&!memcmp(rows,o.rows,k*sizeof(Row));}};
static u64 hsp(const Space&s){u64 h=s.k;for(int i=0;i<s.k*6;i++){u64 x;memcpy(&x,(const char*)s.rows+8*i,8);h=mix(h^x)+i;}return h;}
struct HSp{size_t operator()(const Space&s)const{return hsp(s);}};
static inline int piv(const Row&r){for(int i=0;i<12;i++)if(r[i])return i;return -1;}
static bool addrow(Space&S,Row v){ // RREF, primitive integer rows; false if v is already in S
  for(int q=0;q<S.k;q++){Row&R=S.rows[q];int p=piv(R);if(v[p]){i64 a=R[p],b=v[p],g=0,t[12];
    for(int i=0;i<12;i++){t[i]=a*v[i]-b*R[i];g=std::gcd(g,llabs(t[i]));}if(!g)return false;
    for(int i=0;i<12;i++){i64 z=t[i]/g;if(llabs(z)>1000000)die("row size");v[i]=(int)z;}}}
  int p=piv(v);if(p<0)return false;if(v[p]<0)for(auto&x:v)x=-x;
  {int g=0;for(int x:v)g=std::gcd(g,abs(x));if(g>1)for(auto&x:v)x/=g;}
  for(int q=0;q<S.k;q++){Row&R=S.rows[q];if(R[p]){i64 a=v[p],b=R[p],g=0,t[12];for(int i=0;i<12;i++){t[i]=a*R[i]-b*v[i];g=std::gcd(g,llabs(t[i]));}
    for(int i=0;i<12;i++){i64 z=t[i]/g;if(llabs(z)>1000000)die("row size");R[i]=(int)z;}if(R[piv(R)]<0)for(auto&x:R)x=-x;}}
  if(S.k>=11)die("full");int i=S.k++;while(i>0&&piv(S.rows[i-1])>p){S.rows[i]=S.rows[i-1];i--;}S.rows[i]=v;return true;}
static bool inspace(const Space&S,Row v){Space T=S;return !addrow(T,v);}
// cheap necessary conditions: no row of one sign, no x_i=x_j
static bool quick(const Space&S,int d){
  int pr[12];for(int j=0;j<d;j++)pr[j]=-1;
  for(int q=0;q<S.k;q++){const Row&R=S.rows[q];bool p=0,n=0;int nz=0;int o=-1;for(int j=0;j<d;j++){p|=R[j]>0;n|=R[j]<0;if(R[j]){nz++;o=j;}}
    if(!(p&&n))return false;int pp=piv(R);if(nz==2&&R[pp]==-R[o])return false;pr[pp]=q;}
  for(int a=0;a<S.k;a++)for(int b=a+1;b<S.k;b++){const Row&A=S.rows[a],&B=S.rows[b];int pa=piv(A),pb=piv(B);bool eq=true;
    for(int j=0;j<d&&eq;j++)if(j!=pa&&j!=pb&&(i64)A[j]*B[pb]!=(i64)B[j]*A[pa])eq=false;if(eq)return false;}
  return true;}
static bool lp(const Space&S,int d,vector<i64>*out=nullptr){ // exists x>=1 with Sx=0 ? (exact simplex, Bland)
  int m=S.k;if(!m){if(out)out->assign(d,1);return true;}
  i128 T[11][13];int bas[11];i128 sc[11];
  for(int i=0;i<m;i++){i128 b=0;for(int j=0;j<d;j++){T[i][j]=S.rows[i][j];b-=T[i][j];}if(b<0){for(int j=0;j<d;j++)T[i][j]=-T[i][j];b=-b;}T[i][d]=b;bas[i]=d+i;sc[i]=1;}
  for(;;){int ent=-1;
    for(int j=0;j<d&&ent<0;j++){bool isb=false;for(int i=0;i<m;i++)if(bas[i]==j)isb=true;if(isb)continue;
      i128 N=0,D=1;for(int i=0;i<m;i++)if(bas[i]>=d&&T[i][j]!=0){i128 g=g128(D,sc[i]);i128 a=sc[i]/g;i128 nn=mulc(N,a),t=mulc(T[i][j],D/g),s;if(__builtin_add_overflow(nn,t,&s))die("ov");N=s;D=mulc(D,a);i128 h=g128(N,D);if(h>1){N/=h;D/=h;}}
      if(N>0)ent=j;}
    if(ent<0)break;
    int lv=-1;for(int i=0;i<m;i++)if(T[i][ent]>0){if(lv<0){lv=i;continue;}i128 a=mulc(T[i][d],T[lv][ent]),b=mulc(T[lv][d],T[i][ent]);if(a<b||(a==b&&bas[i]<bas[lv]))lv=i;}
    if(lv<0)die("unbounded");i128 pv=T[lv][ent];
    for(int i=0;i<m;i++)if(i!=lv&&T[i][ent]!=0){i128 f=T[i][ent],g=g128(pv,f),a=pv/g,b=f/g,h=0;
      for(int j=0;j<=d;j++){T[i][j]=subc(mulc(a,T[i][j]),mulc(b,T[lv][j]));h=g128(h,T[i][j]);}
      sc[i]=mulc(sc[i],a);h=g128(h,sc[i]);if(h>1){for(int j=0;j<=d;j++)T[i][j]/=h;sc[i]/=h;}}
    bas[lv]=ent;sc[lv]=pv;}
  for(int i=0;i<m;i++)if(bas[i]>=d&&T[i][d]!=0)return false;
  if(out){i128 L=1;for(int i=0;i<m;i++)if(bas[i]<d){i128 g=g128(L,sc[i]);L=mulc(L,sc[i]/g);}
    vector<i128>x(d,L);for(int i=0;i<m;i++)if(bas[i]<d)x[bas[i]]+=mulc(T[i][d],L/sc[i]);
    out->resize(d);for(int j=0;j<d;j++){if(x[j]>(i128)4e17)die("wit");(*out)[j]=(i64)x[j];}
    for(int q=0;q<m;q++){i128 s=0;for(int j=0;j<d;j++)s+=mulc(S.rows[q][j],x[j]);if(s!=0)die("lp check");}}
  return true;}
static bool kernel(const Space&S,int d,i128*val){ // packed kernel coordinates; digits never carry (checked)
  int pc[12];for(int j=0;j<d;j++)pc[j]=-1;for(int q=0;q<S.k;q++)pc[piv(S.rows[q])]=q;
  int dim=d-S.k;if(dim<=0)return false;int bits=min(40,125/dim);i64 lim=(1LL<<(bits-1))-1;
  for(int j=0;j<d;j++)val[j]=0;int sh=0;
  for(int f=0;f<d;f++)if(pc[f]<0){i64 L=1;for(int q=0;q<S.k;q++){auto&R=S.rows[q];if(R[f]){i64 p=R[piv(R)],g=std::gcd((i64)abs(R[f]),p);L=L/std::gcd(L,p/g)*(p/g);if(L>1000000000000LL)die("pack L");}}
    for(int j=0;j<d;j++){i64 v=0;if(j==f)v=L;else if(pc[j]>=0){auto&R=S.rows[pc[j]];i128 z=-(i128)L*R[f]/R[j];if(z>1000000000000000LL||z<-1000000000000000LL)die("pack v");v=(i64)z;}
      if(llabs(v)>lim/n_)die("pack");val[j]+=(i128)v*((i128)1<<sh);}
    sh+=bits;}
  return true;}
static void setparts(vector<int>rem,int k,Fam&cur,set<Fam>&out,int d){
  int tot=0;for(int x:rem)tot+=x;if(k==0){if(tot==0){Fam f=cur;sort(f.begin(),f.end());out.insert(f);}return;}if(tot<2*k)return;
  int c0=0;while(!rem[c0])c0++;vector<int>g(d,0);g[c0]=1;rem[c0]--;
  function<void(int,int)>rec=[&](int c,int sz){if(c==d){if(sz>=2){u64 code=0;for(int i=0;i<d;i++)code|=(u64)g[i]<<(4*i);cur.push_back(code);setparts(rem,k-1,cur,out,d);cur.pop_back();}return;}
    int mx=rem[c];for(int t=0;t<=mx;t++){g[c]+=t;rem[c]-=t;rec(c+1,sz+t);g[c]-=t;rem[c]+=t;}};
  rec(0,1);}
struct Sub{unordered_map<u64,vector<Fam>>fam;unordered_map<u64,vector<u64>>gr;int d;
  const vector<u64>&groups(u64 C){auto it=gr.find(C);if(it!=gr.end())return it->second;vector<u64>o;
    function<void(int,u64)>sb=[&](int c,u64 g){if(c==d){if(gsize(g)>=2)o.push_back(g);return;}for(int t=0;t<=cnt(C,c);t++)sb(c+1,g|((u64)t<<(4*c)));};sb(0,0);return gr[C]=o;}
  const vector<Fam>&get(u64 C){auto it=fam.find(C);if(it!=fam.end())return it->second;set<Fam>s;
    function<void(u64,u64,Fam&)>rec=[&](u64 rem,u64 last,Fam&f){s.insert(f);vector<u64>gs=groups(rem);for(u64 g:gs)if(g>=last){f.push_back(g);rec(rem-g,g,f);f.pop_back();}};
    Fam f;rec(C,0,f);return fam[C]=vector<Fam>(s.begin(),s.end());}};
static inline bool contains(u64 A,u64 B){ // B<=A digitwise (digits <=12, so bit 3 may be set: compare per digit)
  for(;B;A>>=4,B>>=4)if((A&15)<(B&15))return false;return true;}
struct Info{vector<Fam>R;vector<u64>M;vector<int>cls;vector<Fam>D;};
typedef array<signed char,12> Perm;
struct Ctx{vector<int>m;int d;u64 W;Sub sub;vector<u64>allg;i128 val[12];vector<i128>gs;
  void init(const vector<int>&mm){m=mm;d=m.size();sub.d=d;W=0;for(int c=0;c<d;c++)W|=(u64)m[c]<<(4*c);allg=sub.groups(W);}
  i128 sig(u64 g){i128 s=0;for(int c=0;g;c++,g>>=4)if(g&15)s+=val[c]*(int)(g&15);return s;}
  vector<i128>sums(const Fam&f){vector<i128>s;for(u64 g:f)s.push_back(sig(g));sort(s.begin(),s.end());return s;}
  void reals(const Fam&E,vector<Fam>&R){ // all partitions of W into classes >=2 with the sums of E
    auto y=sums(E);vector<i128>uy;vector<int>mu;for(auto&s:y){if(uy.empty()||uy.back()!=s){uy.push_back(s);mu.push_back(1);}else mu.back()++;}
    vector<pair<u64,int>>C[12];int mxs=n_-2*(k_-1);
    for(u64 g:allg){if(gsize(g)>mxs)continue;i128 s=sig(g);for(size_t i=0;i<uy.size();i++)if(uy[i]==s){C[__builtin_ctzll(g)/4].push_back({g,(int)i});break;}}
    R.clear();Fam cur;function<void(u64,u64)>rec=[&](u64 rem,u64 last){if(!rem){if((int)cur.size()==k_){Fam f=cur;sort(f.begin(),f.end());R.push_back(f);}return;}
      int c=__builtin_ctzll(rem)/4;bool same=last&&(int)__builtin_ctzll(last)/4==c;for(auto&p:C[c])if(mu[p.second]&&(!same||p.first>=last)&&contains(rem,p.first)){mu[p.second]--;cur.push_back(p.first);rec(rem-p.first,p.first);cur.pop_back();mu[p.second]++;}};
    rec(W,0);sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());}
  bool info(const Space&S,const Fam&E,Info&I,bool needD){
    if(!kernel(S,d,val))return false;for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(val[i]==val[j])return false;
    for(u64 C:E)for(u64 g:sub.groups(C)){i128 s=sig(g);for(int c=0;c<d;c++)if(val[c]==s)return false;}
    reals(E,I.R);I.M.clear();for(auto&H:I.R)for(u64 C:H){auto&G=sub.groups(C);I.M.insert(I.M.end(),G.begin(),G.end());}
    sort(I.M.begin(),I.M.end());I.M.erase(unique(I.M.begin(),I.M.end()),I.M.end());
    vector<pair<i128,int>>o;for(size_t i=0;i<I.M.size();i++){i128 s=sig(I.M[i]);for(int c=0;c<d;c++)if(val[c]==s)return false;o.push_back({s,(int)i});}
    sort(o.begin(),o.end());I.cls.assign(I.M.size(),0);int id=-1;for(size_t i=0;i<o.size();i++){if(!i||o[i].first!=o[i-1].first)id++;I.cls[o[i].second]=id;}
    if(needD){I.D.clear();for(auto&H:I.R){vector<Fam>cur{Fam()};for(u64 C:H){vector<Fam>nx;for(auto&a:cur)for(auto&b:sub.get(C)){Fam z=a;z.insert(z.end(),b.begin(),b.end());nx.push_back(z);}cur.swap(nx);}
        for(auto&z:cur){sort(z.begin(),z.end());I.D.push_back(z);}}sort(I.D.begin(),I.D.end());I.D.erase(unique(I.D.begin(),I.D.end()),I.D.end());}
    return true;}
  void refine(const Info&I,u64*h){size_t N=I.M.size();static thread_local vector<u64>hg,hc;static thread_local vector<int>ridx;hg.resize(N);int nc=0;for(int c:I.cls)nc=max(nc,c+1);
    ridx.clear();for(auto&H:I.R)for(u64 g:H)ridx.push_back(lower_bound(I.M.begin(),I.M.end(),g)-I.M.begin());
    int cells=0;for(int it=0;it<12;it++){hc.assign(nc,0);u64 pre[12][13];for(int c=0;c<d;c++)for(int t=1;t<=m[c];t++)pre[c][t]=mix(h[c]*31+t);
      for(size_t i=0;i<N;i++){u64 s=7;for(u64 g=I.M[i];g;){int c=__builtin_ctzll(g)/4,t=cnt(g,c);s+=pre[c][t];g&=~(15ULL<<(4*c));}hg[i]=mix(s);hc[I.cls[i]]+=mix(hg[i]+5);}
      u64 add[12]={0};for(size_t i=0;i<N;i++){u64 z=mix(hg[i]*3+mix(hc[I.cls[i]]));for(u64 g=I.M[i];g;){int c=__builtin_ctzll(g)/4,t=cnt(g,c);add[c]+=mix(z+t);g&=~(15ULL<<(4*c));}}
      size_t q=0;for(auto&H:I.R){u64 s=13;for(size_t j=0;j<H.size();j++)s+=mix(hg[ridx[q+j]]+77);s=mix(s);for(size_t j=0;j<H.size();j++){u64 z=mix(s*5+hg[ridx[q+j]]);for(int c=0;c<d;c++)if(int t=cnt(H[j],c))add[c]+=mix(z+19*t);}q+=H.size();}
      for(int c=0;c<d;c++)h[c]=mix(mix(h[c]+11)+add[c]);
      u64 t[12];copy(h,h+d,t);sort(t,t+d);int n=unique(t,t+d)-t;if(n==d)break;if(n==cells&&it>1)break;cells=n;}}
  typedef vector<int>Key;
  struct Can{Key best;long leaves=0;vector<Perm>eq;vector<Perm>aut;};  // aut: automorphisms found (colour -> colour)
  u64 pg(u64 g,const signed char*p){u64 q=0;while(g){int c=__builtin_ctzll(g)/4;q|=(u64)cnt(g,c)<<(4*p[c]);g&=~(15ULL<<(4*c));}return q;}
  void search(const Space&S,const Info&I,const u64*h0,Can&K,vector<int>&path){u64 h[12];copy(h0,h0+d,h);refine(I,h);
    int o[12];iota(o,o+d,0);sort(o,o+d,[&](int a,int b){return m[a]!=m[b]?m[a]>m[b]:h[a]<h[b];});
    int bs=0,bl=99;for(int i=0;i<d;){int j=i;while(j<d&&h[o[j]]==h[o[i]]&&m[o[j]]==m[o[i]])j++;if(j-i>1&&j-i<bl){bl=j-i;bs=i;}i=j;}
    if(bl==99){K.leaves++;Perm p{};for(int i=0;i<d;i++)p[o[i]]=i;Space Z;for(int q=0;q<S.k;q++){Row w{};for(int c=0;c<d;c++)w[p[c]]=S.rows[q][c];addrow(Z,w);}
      Key k;k.push_back(Z.k);for(int q=0;q<Z.k;q++)for(int c=0;c<d;c++)k.push_back(Z.rows[q][c]);
      Fam b;for(auto&H:I.R){Fam f;for(u64 g:H)f.push_back(pg(g,p.data()));sort(f.begin(),f.end());if(b.empty()||f<b)b=f;}for(u64 g:b){k.push_back((int)(g>>24));k.push_back((int)(g&0xffffff));}
      if(K.best.empty()||k<K.best){K.best=k;K.eq.clear();}
      if(k==K.best){if(!K.eq.empty()){Perm a{},inv{};for(int c=0;c<d;c++)inv[K.eq[0][c]]=c;bool id=true;for(int c=0;c<d;c++){a[c]=inv[p[c]];id&=a[c]==c;}if(!id)K.aut.push_back(a);}K.eq.push_back(p);}return;}
    // orbit pruning with the automorphisms found so far that fix the path pointwise (sound: each is an automorphism)
    vector<int>done;for(int x=bs;x<bs+bl;x++){int c=o[x];
      if(!done.empty()){int uf[12];for(int i=0;i<d;i++)uf[i]=i;function<int(int)>f=[&](int i){return uf[i]==i?i:uf[i]=f(uf[i]);};
        for(auto&a:K.aut){bool fx=true;for(int q:path)if(a[q]!=q){fx=false;break;}if(fx)for(int i=0;i<d;i++)uf[f(i)]=f(a[i]);}
        bool sk=false;for(int q:done)if(f(q)==f(c)){sk=true;break;}if(sk)continue;}
      done.push_back(c);u64 g[12];copy(h,h+d,g);g[c]=mix(g[c]^0xabcdefULL);path.push_back(c);search(S,I,g,K,path);path.pop_back();}}
  void canon(const Space&S,const Info&I,Can&K){u64 h[12];for(int c=0;c<d;c++)h[c]=mix(m[c]);vector<int>path;search(S,I,h,K,path);}
};
