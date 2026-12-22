// Unordered enumeration of reduced sum-free pairs (W,y) of rank r, |W|=n, up to renaming of colours.
// State = (multiplicities m, relation space V, base realization E).  A state is admissible iff
//   V^perp meets the open positive orthant, no two colours coincide, and the generic pair is sum-free.
// All arithmetic is exact. Values are kept as vectors in ker(V) (packed), so "generic" is exact, not random.
// usage: enum r n outfile [threads]
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#include <unistd.h>
#include <thread>
#include <mutex>
#include <atomic>
using namespace std;
typedef unsigned long long u64; typedef long long i64; typedef __int128 i128;
static int r_,n_,k_;
[[noreturn]] static void die(const char*s){fprintf(stderr,"FATAL %s\n",s);_exit(3);}
static inline i128 mulc(i128 a,i128 b){i128 c; if(__builtin_mul_overflow(a,b,&c))die("overflow");return c;}
static inline i128 subc(i128 a,i128 b){i128 c; if(__builtin_sub_overflow(a,b,&c))die("overflow");return c;}
static i128 g128(i128 a,i128 b){if(a<0)a=-a;if(b<0)b=-b;while(b){i128 t=a%b;a=b;b=t;}return a;}
static inline u64 mix(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
// group: 4 bits per colour
static inline int cnt(u64 g,int c){return (g>>(4*c))&15;}
static inline int gsize(u64 g){int s=0;while(g){s+=g&15;g>>=4;}return s;}
typedef vector<u64> Fam;               // sorted list of groups
typedef array<int,12> Row;
struct Space{ vector<Row> rows; };     // primitive integer RREF, pivots increasing, pivot>0
static int piv(const Row&r){for(int i=0;i<12;i++)if(r[i])return i;return -1;}
static bool addrow(Space&S,Row v){
  for(auto&R:S.rows){int p=piv(R); if(v[p]){i64 a=R[p],b=v[p];i64 g=0;i64 t[12];
    for(int i=0;i<12;i++){t[i]=a*v[i]-b*R[i];g=std::gcd(g,llabs(t[i]));} if(g==0)return false;
    for(int i=0;i<12;i++){i64 q=t[i]/g; if(llabs(q)>1000000)die("row size"); v[i]=(int)q;}}}
  int p=piv(v); if(p<0)return false; if(v[p]<0)for(auto&x:v)x=-x;
  {int g=0;for(int x:v)g=std::gcd(g,abs(x));for(auto&x:v)x/=g;}
  for(auto&R:S.rows)if(R[p]){i64 a=v[p],b=R[p],g=0,t[12];for(int i=0;i<12;i++){t[i]=a*R[i]-b*v[i];g=std::gcd(g,llabs(t[i]));}
    for(int i=0;i<12;i++){i64 q=t[i]/g;if(llabs(q)>1000000)die("row size");R[i]=(int)q;} if(R[piv(R)]<0)for(auto&x:R)x=-x;}
  S.rows.push_back(v); sort(S.rows.begin(),S.rows.end(),[](const Row&a,const Row&b){return piv(a)<piv(b);});
  return true;}
// exact feasibility: x>=1, Vx=0.  integer-tableau simplex, Bland
static bool lp(const Space&S,int d,vector<i64>*out=nullptr){
  int m=S.rows.size(); if(m==0){if(out)out->assign(d,1);return true;}
  for(auto&R:S.rows){bool p=0,q=0;for(int j=0;j<d;j++){p|=R[j]>0;q|=R[j]<0;} if(!(p&&q))return false;}
  vector<vector<i128>>T(m,vector<i128>(d+1)); vector<int>bas(m);
  for(int i=0;i<m;i++){i128 b=0;for(int j=0;j<d;j++){T[i][j]=S.rows[i][j];b-=T[i][j];} if(b<0){for(int j=0;j<d;j++)T[i][j]=-T[i][j];b=-b;} T[i][d]=b;bas[i]=d+i;}
  // each row i has its own positive scale; artificial columns are not stored (they never re-enter)
  vector<i128> sc(m,1); // coefficient of basic variable in row i
  for(;;){
    // minimise sum of artificials: reduced cost of col j = -sum_{i art} T[i][j]/sc[i]
    int ent=-1;
    for(int j=0;j<d&&ent<0;j++){ bool isb=false;for(int i=0;i<m;i++)if(bas[i]==j)isb=true; if(isb)continue;
      // rational sum
      i128 N=0,D=1; for(int i=0;i<m;i++)if(bas[i]>=d&&T[i][j]!=0){i128 g=g128(D,sc[i]);i128 a=sc[i]/g; i128 nn=mulc(N,a);i128 t=mulc(T[i][j],D/g); i128 s;if(__builtin_add_overflow(nn,t,&s))die("ov");N=s;D=mulc(D,a);i128 h=g128(N,D);if(h>1){N/=h;D/=h;}}
      if(N>0)ent=j; }
    if(ent<0)break;
    int lv=-1; for(int i=0;i<m;i++)if(T[i][ent]>0){ if(lv<0){lv=i;continue;}
      i128 a=mulc(T[i][d],T[lv][ent]),b=mulc(T[lv][d],T[i][ent]); if(a<b||(a==b&&bas[i]<bas[lv]))lv=i;}
    if(lv<0)die("unbounded");
    i128 pv=T[lv][ent];
    for(int i=0;i<m;i++)if(i!=lv&&T[i][ent]!=0){i128 f=T[i][ent];i128 g=g128(pv,f);i128 a=pv/g,b=f/g;i128 h=0;
      for(int j=0;j<=d;j++){T[i][j]=subc(mulc(a,T[i][j]),mulc(b,T[lv][j]));h=g128(h,T[i][j]);}
      sc[i]=mulc(sc[i],a); h=g128(h,sc[i]); if(h>1){for(int j=0;j<=d;j++)T[i][j]/=h;sc[i]/=h;}}
    bas[lv]=ent; sc[lv]=pv;
  }
  for(int i=0;i<m;i++)if(bas[i]>=d&&T[i][d]!=0)return false;
  if(out){ i128 L=1; for(int i=0;i<m;i++)if(bas[i]<d){i128 g=g128(L,sc[i]);L=mulc(L,sc[i]/g);} 
    vector<i128>x(d,L); for(int i=0;i<m;i++)if(bas[i]<d)x[bas[i]]+=mulc(T[i][d],L/sc[i]);
    out->resize(d);for(int j=0;j<d;j++){if(x[j]>(i128)4e17)die("wit");(*out)[j]=(i64)x[j];}
    for(auto&R:S.rows){i128 s=0;for(int j=0;j<d;j++)s+=mulc(R[j],x[j]);if(s!=0)die("lp check");}
  }
  return true;}
static bool kernel(const Space&S,int d,vector<i128>&val){ // packed kernel coordinates of the colours
  vector<int>pc(d,-1);for(size_t i=0;i<S.rows.size();i++)pc[piv(S.rows[i])]=i;
  val.assign(d,0); i128 base=1; int k=0;
  for(int f=0;f<d;f++)if(pc[f]<0){ i64 L=1;for(auto&R:S.rows)if(R[f]){i64 p=R[piv(R)];i64 g=std::gcd((i64)abs(R[f]),p);L=L/std::gcd(L,p/g)*(p/g);}
    for(int j=0;j<d;j++){i64 v=0;if(j==f)v=L;else if(pc[j]>=0){auto&R=S.rows[pc[j]];v=-L*R[f]/R[j];}
      if(llabs(v)*n_>=((d-(int)S.rows.size()<=6)?500000:500))die("pack"); val[j]+=base*v;}
    base*=((d-(int)S.rows.size()<=6)?(1<<20):1024); k++; }
  if(k==0)return false;return true;}
static void setparts(vector<int>rem,int k,Fam&cur,set<Fam>&out,int d){ // colour partitions into k classes of size>=2
  int tot=0;for(int x:rem)tot+=x; if(k==0){if(tot==0){Fam f=cur;sort(f.begin(),f.end());out.insert(f);}return;} if(tot<2*k)return;
  int c0=0;while(!rem[c0])c0++; vector<int>g(d,0);g[c0]=1;rem[c0]--;
  function<void(int,int)>rec=[&](int c,int sz){ if(c==d){ if(sz>=2){u64 code=0;for(int i=0;i<d;i++)code|=(u64)g[i]<<(4*i);cur.push_back(code);setparts(rem,k-1,cur,out,d);cur.pop_back();}return;}
    int mx=rem[c]; for(int t=0;t<=mx;t++){g[c]+=t;rem[c]-=t;rec(c+1,sz+t);g[c]-=t;rem[c]+=t;} };
  rec(0,1);}
struct Sub{ // submultisets & families inside a class, cached
  map<u64,vector<Fam>> fam; int d;
  const vector<Fam>& get(u64 C){auto it=fam.find(C);if(it!=fam.end())return it->second;
    set<Fam>s; // families of disjoint groups inside C
    function<void(u64,u64,Fam&)>rec=[&](u64 rem,u64 last,Fam&f){s.insert(f); // choose next group >= last
      vector<u64>gs;function<void(int,u64)>sb=[&](int c,u64 g){if(c==d){if(gsize(g)>=2&&g>=last)gs.push_back(g);return;}for(int t=0;t<=cnt(rem,c);t++)sb(c+1,g|((u64)t<<(4*c)));};
      sb(0,0);for(u64 g:gs){f.push_back(g);rec(rem-g,g,f);f.pop_back();}};
    Fam f;rec(C,0,f);return fam[C]=vector<Fam>(s.begin(),s.end());}
};
struct Info{ vector<Fam> R; vector<u64> M; vector<int> cls; vector<Fam> D; };
struct Ctx{ vector<int>m;int d;vector<Fam>parts;Sub sub;
  vector<i128>val; i128 sig(u64 g){i128 s=0;for(int c=0;g;c++,g>>=4)s+=val[c]*(int)(g&15);return s;}
  vector<i128> sums(const Fam&f){vector<i128>s;for(u64 g:f)s.push_back(sig(g));sort(s.begin(),s.end());return s;}
  bool info(const Space&S,const Fam&E,Info&I,bool needD){
    if(!kernel(S,d,val))return false;
    {auto v=val;sort(v.begin(),v.end());for(int i=0;i+1<d;i++)if(v[i]==v[i+1])return false;}
    auto y=sums(E);I.R.clear();for(auto&H:parts)if(sums(H)==y)I.R.push_back(H);
    set<u64>M;for(auto&H:I.R)for(u64 C:H)for(auto&f:sub.get(C))if(f.size()==1)M.insert(f[0]);
    I.M.assign(M.begin(),M.end());I.cls.resize(I.M.size());map<i128,int>id;
    set<i128>vs(val.begin(),val.end());
    for(size_t i=0;i<I.M.size();i++){i128 s=sig(I.M[i]);if(vs.count(s))return false;auto it=id.emplace(s,(int)id.size()).first;I.cls[i]=it->second;}
    if(needD){set<Fam>D;for(auto&H:I.R){vector<Fam>cur{Fam()};for(u64 C:H){vector<Fam>nx;for(auto&a:cur)for(auto&b:sub.get(C)){Fam z=a;z.insert(z.end(),b.begin(),b.end());nx.push_back(z);}cur.swap(nx);}
        for(auto&z:cur){sort(z.begin(),z.end());D.insert(z);}}I.D.assign(D.begin(),D.end());}
    return true;}
  // canonical key
  vector<u64> refine(const Info&I,vector<u64>h){
    int nc=0;for(int c:I.cls)nc=max(nc,c+1);
    size_t cells=0; for(int it=0;it<12;it++){ vector<u64>hg(I.M.size()),hc(nc,0);
      unordered_map<u64,u64>gm;
      for(size_t i=0;i<I.M.size();i++){u64 s=7;for(int c=0;c<d;c++)if(int t=cnt(I.M[i],c))s+=mix(h[c]*31+t);hg[i]=mix(s);hc[I.cls[i]]+=mix(hg[i]+5);gm[I.M[i]]=hg[i];}
      vector<u64>nh(d);for(int c=0;c<d;c++)nh[c]=mix(h[c]+11);
      vector<u64>add(d,0);
      for(size_t i=0;i<I.M.size();i++){u64 z=mix(hg[i]*3+mix(hc[I.cls[i]]));for(int c=0;c<d;c++)if(int t=cnt(I.M[i],c))add[c]+=mix(z+t);}
      for(auto&H:I.R){u64 s=13;for(u64 g:H)s+=mix(gm[g]+77);s=mix(s);for(u64 g:H){u64 z=mix(s*5+gm[g]);for(int c=0;c<d;c++)if(int t=cnt(g,c))add[c]+=mix(z+19*t);}}
      for(int c=0;c<d;c++)nh[c]=mix(nh[c]+add[c]);
      h=nh;set<u64>q(h.begin(),h.end());if(q.size()==(size_t)d)break;if(q.size()==cells&&it>1)break;cells=q.size();}
    return h;}
  typedef vector<int> Key;
  void leaf(const Space&S,const Info&I,const vector<u64>&h,Key&best,bool type){
    vector<int>o(d);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int a,int b){return m[a]!=m[b]?m[a]>m[b]:h[a]<h[b];});
    vector<int>pos(d);for(int i=0;i<d;i++)pos[o[i]]=i;
    auto pg=[&](u64 g){u64 q=0;for(int c=0;c<d;c++)q|=(u64)cnt(g,c)<<(4*pos[c]);return q;};
    Key K; auto pushg=[&](u64 g){K.push_back((int)(g>>24));K.push_back((int)(g&0xffffff));};
    if(!type){Space Z;for(auto&R:S.rows){Row q{};for(int c=0;c<d;c++)q[pos[c]]=R[c];addrow(Z,q);} K.push_back(Z.rows.size());for(auto&R:Z.rows)for(int c=0;c<d;c++)K.push_back(R[c]);
      Fam b;for(auto&H:I.R){Fam f;for(u64 g:H)f.push_back(pg(g));sort(f.begin(),f.end());if(b.empty()||f<b)b=f;}for(u64 g:b)pushg(g);}
    if(best.empty()||K<best)best=K;}
  void search(const Space&S,const Info&I,vector<u64>h,Key&best,long&leaves){
    h=refine(I,h);map<u64,vector<int>>cell;for(int c=0;c<d;c++)cell[h[c]].push_back(c);
    const vector<int>*pick=nullptr;for(auto&p:cell)if(p.second.size()>1&&(!pick||p.second.size()<pick->size()))pick=&p.second;
    if(!pick){leaves++;leaf(S,I,h,best,false);return;}
    for(int c:*pick){auto g=h;g[c]=mix(g[c]^0xabcdefULL);search(S,I,g,best,leaves);}}
  Key canon(const Space&S,const Info&I){vector<u64>h(d);for(int c=0;c<d;c++)h[c]=mix(m[c]);Key b;long l=0;search(S,I,h,b,l);return b;}
};
static mutex mu; static FILE*fo; static atomic<long> tot(0),nodes(0),lps(0);
static bool badvec(const Row&v,int d){int p=0,q=0;for(int j=0;j<d;j++){if(v[j]>0)p+=v[j];else q-=v[j];}return p<2||q<2;}
static void run(vector<int>m){
  Ctx C;C.m=m;C.d=m.size();C.sub.d=C.d;int d=C.d;{set<Fam>s;Fam cur;setparts(m,k_,cur,s,d);C.parts.assign(s.begin(),s.end());}
  set<Ctx::Key>seen; struct St{Space S;Fam E;};vector<St>stk;long cntm=0;
  auto push=[&](const Space&S,const Fam&E){vector<i128>keep=C.val; /* info() overwrites C.val, which the caller still uses */ Info I;if(C.info(S,E,I,false)){auto k=C.canon(S,I);if(seen.insert(k).second)stk.push_back({S,E});}C.val=keep;};
  for(auto&E:C.parts)push(Space(),E);
  while(!stk.empty()){St s=stk.back();stk.pop_back();Info I;if(!C.info(s.S,s.E,I,true))die("info");cntm++;nodes++;
    {vector<i64>x;if(!lp(s.S,d,&x))die("lp2");string o;for(int v:m)o+=to_string(v)+" ";o+="|";for(auto&R:s.S.rows){for(int j=0;j<d;j++)o+=" "+to_string(R[j]);o+=" ;";}o+="|";for(u64 g:s.E)o+=" "+to_string(g);o+="|";for(i64 v:x)o+=" "+to_string(v);
     o+="| "+to_string(I.R.size())+"\n";lock_guard<mutex>l(mu);fputs(o.c_str(),fo);}
    set<vector<Row>>loc;
    auto trysys=[&](const Fam&a0,const Fam&b0){ // cancel common groups, all matchings
      Fam a,b;{size_t i=0,j=0;while(i<a0.size()||j<b0.size()){if(j==b0.size()||(i<a0.size()&&a0[i]<b0[j]))a.push_back(a0[i++]);else if(i==a0.size()||b0[j]<a0[i])b.push_back(b0[j++]);else{i++;j++;}}}
      if(a.size()!=b.size()||a.size()<2)return; 
      int t=a.size();vector<vector<Row>>dv(t,vector<Row>(t));vector<vector<char>>ok(t,vector<char>(t));
      for(int i=0;i<t;i++)for(int j=0;j<t;j++){Row v{};for(int c=0;c<d;c++)v[c]=cnt(a[i],c)-cnt(b[j],c);dv[i][j]=v;ok[i][j]=!badvec(v,d);}
      vector<int>p(t);vector<char>used(t,0);
      function<void(int,const Space&)>rec=[&](int i,const Space&Z){ if(i==t){ if(Z.rows.size()==s.S.rows.size())return; if(!loc.insert(Z.rows).second)return; lps++; if(!lp(Z,d))return; push(Z,s.E);return;}
        for(int j=0;j<t;j++)if(!used[j]&&ok[i][j]){ if(j&&b[j]==b[j-1]&&!used[j-1])continue; used[j]=1;Space Y=Z;addrow(Y,dv[i][j]);rec(i+1,Y);used[j]=0;}};
      rec(0,s.S);};
    set<Fam>RS(I.R.begin(),I.R.end());
    for(auto&H:C.parts)if(!RS.count(H))trysys(s.E,H);
    // proper fibres: same content, same number of groups, rank 3..r-1
    map<pair<u64,int>,vector<const Fam*>>by;for(auto&f:I.D){int rk=0;u64 c=0;for(u64 g:f){rk+=gsize(g)-1;c+=g;}if(rk>=3&&rk<r_&&f.size()>=2)by[{c,(int)f.size()}].push_back(&f);}
    for(auto&kv:by){auto&L=kv.second;vector<vector<i128>>ss;for(auto*f:L)ss.push_back(C.sums(*f));for(size_t i=0;i<L.size();i++)for(size_t j=i+1;j<L.size();j++)if(ss[i]!=ss[j])trysys(*L[i],*L[j]);}
  }
  tot+=cntm; }
int main(int ac,char**av){r_=atoi(av[1]);n_=atoi(av[2]);k_=n_-r_;fo=fopen(av[3],"w");int th=ac>4?atoi(av[4]):4;
  vector<vector<int>>ms;function<void(int,int,vector<int>&)>pp=[&](int rem,int mx,vector<int>&c){if(!rem){ms.push_back(c);return;}for(int a=min(rem,mx);a>=1;a--){c.push_back(a);pp(rem-a,a,c);c.pop_back();}};vector<int>c;pp(n_,n_,c);
  reverse(ms.begin(),ms.end());atomic<size_t>ix(0);vector<thread>T;auto t0=chrono::steady_clock::now();
  for(int i=0;i<th;i++)T.emplace_back([&]{size_t j;while((j=ix++)<ms.size()){run(ms[j]);}});for(auto&t:T)t.join();fclose(fo);
  printf("r=%d n=%d states=%ld lps=%ld sec=%.1f\n",r_,n_,tot.load(),lps.load(),chrono::duration<double>(chrono::steady_clock::now()-t0).count());}
