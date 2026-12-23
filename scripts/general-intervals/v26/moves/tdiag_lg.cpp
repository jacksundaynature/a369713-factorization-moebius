// copy of scripts/general-intervals/rank6/tdiag.cpp; only change: in mode c, families with one member are joined to an extra node (label 3),
// so that isomorphisms of diagrams must map groups to groups (= local gluings, moves25.md Corollary 4.3)
// Types of pairs, intervals [W,y] and diagrams D -> [W,y]; does not use core.h.
// tdiag s r  < states   one record per state: n | type (128-bit hash of the canonical form) | hI | hD | |I| | |D| | #R | line
// tdiag f r  < states   n | type hash | full canonical form of the type (to compare types exactly)
// tdiag h r  < states   only counts states in which two interval classes share a 64-bit lookup hash (count on stderr)
// tdiag c r  < groups   explicit isomorphism tests inside groups of states "file:line file:line ..."
// tdiag b r n V         brute force: all reduced sum-free pairs with |W| = n and values 1..V, one record per pair
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef unsigned long long u64; typedef long long i64; typedef __int128 i128;
[[noreturn]] static void die(const char*s){fprintf(stderr,"FATAL %s\n",s);exit(3);}
static inline u64 mx(u64 x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);}
static inline int ct(u64 g,int c){return (g>>(4*c))&15;}
static int gs(u64 g){int s=0;while(g){s+=g&15;g>>=4;}return s;}
typedef vector<u64> F;
#ifndef TEST_HASH_BITS
#define TEST_HASH_BITS 64
#endif
static const u64 HMASK=TEST_HASH_BITS>=64?~0ULL:((1ULL<<(TEST_HASH_BITS%64))-1); // short lookup hashes force collisions (regression test)
static long ncoll=0;static bool countonly=false,fullform=false;
struct HF{size_t operator()(const F&f)const{u64 h=f.size();for(u64 x:f)h=mx(h^x);return h&HMASK;}};
struct P{ // a pair: colours 0..d-1 with multiplicities m and values val (distinct), base realization E
  int d,n,r,k;vector<int>m;vector<i128>val;F E;
  i128 sg(u64 g)const{i128 s=0;for(int c=0;c<d;c++)s+=val[c]*ct(g,c);return s;}
  u64 Wc()const{u64 w=0;for(int c=0;c<d;c++)w|=(u64)m[c]<<(4*c);return w;}
};
static void subs(u64 C,int d,vector<u64>&out){ // all sub-multisets of C with >=2 elements
  out.clear();function<void(int,u64)>f=[&](int c,u64 g){if(c==d){if(gs(g)>=2)out.push_back(g);return;}for(int t=0;t<=ct(C,c);t++)f(c+1,g|((u64)t<<(4*c)));};f(0,0);}
static bool leq(u64 a,u64 b){for(;a;a>>=4,b>>=4)if((a&15)>(b&15))return false;return true;}
// realizations: partitions of W into classes (any size >=1) whose sums are the multiset Y
static void reals(const P&p,const vector<i128>&Y,vector<F>&R,bool&single){
  vector<i128>y=Y;sort(y.begin(),y.end());R.clear();single=false;F cur;vector<char>used(y.size(),0);
  function<void(u64)>rec=[&](u64 rem){if(!rem){for(char u:used)if(!u)return;F f;for(u64 g:cur)if(gs(g)>=2)f.push_back(g);else single=true;sort(f.begin(),f.end());R.push_back(f);return;}
    int c0=0;while(!ct(rem,c0))c0++;u64 one=1ULL<<(4*c0);
    function<void(int,u64)>gen=[&](int c,u64 g){if(c==p.d){i128 s=p.sg(g);for(size_t i=0;i<y.size();i++)if(!used[i]&&y[i]==s){used[i]=1;cur.push_back(g);rec(rem-g);cur.pop_back();used[i]=0;break;}return;}
      int lo=c==c0?1:0;for(int t=lo;t<=ct(rem,c)-(c==c0?0:0);t++){if(c==c0&&t>ct(rem,c))break;gen(c+1,g|((u64)t<<(4*c)));}};
    gen(0,0);};
  rec(p.Wc());sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());}
static map<u64,vector<F>>famc;
static const vector<F>&fams(u64 C,int d){ // families of disjoint groups packing into the class C
  auto it=famc.find(C);if(it!=famc.end())return it->second;set<F>s;F f;vector<u64>tmp;
  function<void(u64,u64)>rec=[&](u64 rem,u64 last){s.insert(f);vector<u64>g;subs(rem,d,g);for(u64 x:g)if(x>=last){f.push_back(x);rec(rem-x,x);f.pop_back();}};
  rec(C,0);return famc[C]=vector<F>(s.begin(),s.end());}
struct Out{u64 th[2];u64 hI,hD;long nI,nD;int nR;bool ok;};
static size_t ndist(const vector<u64>&h){ // number of distinct values (open addressing)
  static thread_local vector<u64>tb;size_t sz=16;while(sz<2*h.size())sz<<=1;tb.assign(sz,0);size_t c=0;bool z=false;
  for(u64 x:h){if(!x){if(!z){z=true;c++;}continue;}size_t i=mx(x)&(sz-1);while(tb[i]&&tb[i]!=x)i=(i+1)&(sz-1);if(!tb[i]){tb[i]=x;c++;}}return c;}
static u64 wl(int N,const vector<array<int,3>>&A,u64 seed){ // colour refinement until stable; invariant of the labelled digraph
  vector<int>st(N+1,0);for(auto&a:A){st[a[0]+1]++;st[a[1]+1]++;}for(int i=0;i<N;i++)st[i+1]+=st[i];
  vector<int>nb(st[N]),lb(st[N]);{vector<int>pos(st.begin(),st.end()-1);for(auto&a:A){nb[pos[a[0]]]=a[1];lb[pos[a[0]]++]=a[2]+2;nb[pos[a[1]]]=a[0];lb[pos[a[1]]++]=-a[2]+2;}}
  // labels are +-1, +-2: index l+2 in 0..4; term(j,l) = mx(h[j]*31+(l+7))
  vector<u64>h(N,seed),t(N),tm(5*(size_t)N);size_t cells=1;
  for(int it=0;it<200;it++){for(int j=0;j<N;j++){u64 b=h[j]*31;for(int l=0;l<5;l++)if(l!=2)tm[5*(size_t)j+l]=mx(b+(u64)(l-2+7));}
    for(int i=0;i<N;i++){u64 s=0;for(int e=st[i];e<st[i+1];e++)s+=tm[5*(size_t)nb[e]+lb[e]];t[i]=mx(h[i]^mx(s));}
    h.swap(t);size_t c=ndist(h);if(c==cells&&it>0)break;cells=c;}
  sort(h.begin(),h.end());u64 z=N;for(u64 x:h)z=mx(z^x);return z;}
typedef array<signed char,12> Pm;
struct Can{const P*p;const vector<F>*R;const vector<vector<F>>*Fb;vector<u64>best;vector<Pm>aut;Pm first;bool have=false;
  u64 pg(u64 g,const Pm&q){u64 z=0;for(int c=0;c<p->d;c++)z|=(u64)ct(g,c)<<(4*q[c]);return z;}
  F pf(const F&f,const Pm&q){F z;for(u64 g:f)z.push_back(pg(g,q));sort(z.begin(),z.end());return z;}
  void refine(vector<u64>&h){int d=p->d;size_t cells=0;
    for(int it=0;it<20;it++){vector<u64>add(d,0);auto hg=[&](u64 g){u64 s=3;for(int c=0;c<d;c++)if(ct(g,c))s+=mx(h[c]*17+ct(g,c));return mx(s);};
      for(auto&H:*R){u64 hh=5;for(u64 g:H)hh+=mx(hg(g));hh=mx(hh);for(u64 g:H){u64 z=mx(hh*7+hg(g));for(int c=0;c<d;c++)if(ct(g,c))add[c]+=mx(z+ct(g,c));}}
      for(auto&fb:*Fb){vector<u64>fh;u64 bh=11;for(auto&f:fb){u64 s=13;for(u64 g:f)s+=mx(hg(g)+1);fh.push_back(mx(s));bh+=mx(fh.back());}bh=mx(bh);
        for(size_t i=0;i<fb.size();i++)for(u64 g:fb[i]){u64 z=mx(bh*3+fh[i]*5+hg(g));for(int c=0;c<d;c++)if(ct(g,c))add[c]+=mx(z+ct(g,c));}}
      for(int c=0;c<d;c++)h[c]=mx(h[c]*0x1234567ULL+add[c]);vector<u64>q=h;sort(q.begin(),q.end());size_t n=unique(q.begin(),q.end())-q.begin();if(n==(size_t)d||(n==cells&&it>0))break;cells=n;}}
  void search(vector<u64>h,vector<int>&path){refine(h);int d=p->d;vector<int>o(d);iota(o.begin(),o.end(),0);
    sort(o.begin(),o.end(),[&](int a,int b){return p->m[a]!=p->m[b]?p->m[a]>p->m[b]:h[a]<h[b];});
    int bs=0,bl=99;for(int i=0;i<d;){int j=i;while(j<d&&h[o[j]]==h[o[i]]&&p->m[o[j]]==p->m[o[i]])j++;if(j-i>1&&j-i<bl){bl=j-i;bs=i;}i=j;}
    if(bl==99){Pm q{};for(int i=0;i<d;i++)q[o[i]]=i;vector<u64>k;for(int i=0;i<d;i++)k.push_back(p->m[o[i]]);k.push_back(~0ULL);
      vector<F>r;for(auto&H:*R)r.push_back(pf(H,q));sort(r.begin(),r.end());for(auto&f:r){for(u64 g:f)k.push_back(g);k.push_back(~1ULL);}k.push_back(~0ULL);
      vector<vector<F>>fb;for(auto&b:*Fb){vector<F>z;for(auto&f:b)z.push_back(pf(f,q));sort(z.begin(),z.end());fb.push_back(z);}sort(fb.begin(),fb.end());
      for(auto&b:fb){for(auto&f:b){for(u64 g:f)k.push_back(g);k.push_back(~1ULL);}k.push_back(~2ULL);}
      if(!have||k<best){best=k;first=q;have=true;}else if(k==best){Pm a{},inv{};for(int c=0;c<d;c++)inv[first[c]]=c;for(int c=0;c<d;c++)a[c]=inv[q[c]];aut.push_back(a);}return;}
    vector<int>done;for(int x=bs;x<bs+bl;x++){int c=o[x];
      if(!done.empty()){int uf[12];for(int i=0;i<d;i++)uf[i]=i;function<int(int)>f=[&](int i){return uf[i]==i?i:uf[i]=f(uf[i]);};
        for(auto&a:aut){bool fx=true;for(int q:path)if(a[q]!=q){fx=false;break;}if(fx)for(int i=0;i<d;i++)uf[f(i)]=f(a[i]);}
        bool sk=false;for(int q:done)if(f(q)==f(c))sk=true;if(sk)continue;}
      done.push_back(c);vector<u64>g=h;g[c]=mx(g[c]^0xabcdefULL);path.push_back(c);search(g,path);path.pop_back();}}};
struct Gr{int N=0;vector<array<int,3>>A;};static Gr*capI=nullptr,*capD=nullptr;
static Out analyse(P&p){Out o{};o.ok=false;int d=p.d;
  for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(p.val[i]==p.val[j])die("values not distinct");
  vector<i128>Y;for(u64 g:p.E)Y.push_back(p.sg(g));
  for(auto&y:Y)for(int c=0;c<d;c++)if(y==p.val[c])return o; // y meets W: not reduced sum-free
  vector<F>R;bool single;reals(p,Y,R,single);if(single)return o;
  set<u64>M;vector<u64>t;for(auto&H:R)for(u64 C:H){subs(C,d,t);for(u64 g:t)M.insert(g);}
  for(u64 g:M){i128 s=p.sg(g);for(int c=0;c<d;c++)if(s==p.val[c])return o;}
  o.ok=true;o.nR=R.size();
  // D
  vector<F>D;{for(auto&H:R){vector<F>cur{F()};for(u64 C:H){vector<F>nx;for(auto&a:cur)for(auto&b:fams(C,d)){F z=a;z.insert(z.end(),b.begin(),b.end());nx.push_back(z);}cur.swap(nx);}
      for(auto&z:cur){sort(z.begin(),z.end());D.push_back(std::move(z));}}sort(D.begin(),D.end());D.erase(unique(D.begin(),D.end()),D.end());}
  HF hf;unordered_map<u64,vector<int>>ix;ix.reserve(2*D.size());for(size_t i=0;i<D.size();i++)ix[hf(D[i])].push_back(i);
  // interval classes: (content, sorted sums)
  unordered_map<u64,i128>sgc;auto SG=[&](u64 g){auto it=sgc.find(g);if(it!=sgc.end())return it->second;i128 v=p.sg(g);sgc.emplace(g,v);return v;};
  unordered_map<u64,vector<int>>cl;vector<pair<u64,vector<i128>>>ck;vector<int>q(D.size());vector<int>rk(D.size());
  for(size_t i=0;i<D.size();i++){u64 c=0;vector<i128>s;int r=0;for(u64 g:D[i]){c+=g;s.push_back(SG(g));r+=gs(g)-1;}sort(s.begin(),s.end());rk[i]=r;
    u64 h=mx(c);for(auto&x:s){h=mx(h*0x9e3779b97f4a7c15ULL+(u64)x);h=mx(h*0x9e3779b97f4a7c15ULL+(u64)(x>>64));}h&=HMASK;auto&L=cl[h];int f=-1;
    for(int j:L)if(ck[j].first==c&&ck[j].second==s){f=j;break;}if(f<0){f=ck.size();L.push_back(f);ck.push_back({c,s});}q[i]=f;}
  // fibres of rank 3..r-1 with >=2 members; top fibre must be R
  if(ck.size()!=cl.size())ncoll++; // two classes shared a lookup hash (handled exactly)
  vector<vector<int>>fib(ck.size());for(size_t i=0;i<D.size();i++)fib[q[i]].push_back(i);
  vector<vector<F>>Fb;for(auto&v:fib){if(v.size()<2)continue;int r=rk[v[0]];if(r<3)die("fibre of rank<3");
    if(r==p.r){if(v.size()!=R.size())die("top fibre");continue;}vector<F>b;for(int i:v)b.push_back(D[i]);Fb.push_back(b);}
  sort(Fb.begin(),Fb.end());
  if(countonly)return o;
  // covers
  vector<array<int,3>>AD,AI;vector<u64>icv;static unordered_map<u64,vector<u64>>spc;
  for(size_t i=0;i<D.size();i++){const F&f=D[i];for(size_t a=0;a<f.size();a++){if(a&&f[a]==f[a-1])continue;u64 g=f[a];auto sit=spc.find(g);if(sit==spc.end()){vector<u64>sp;
        function<void(int,u64)>gen=[&](int c,u64 h){if(c==d){if(h&&h!=g&&h<=g-h)sp.push_back(h);return;}for(int t=0;t<=ct(g,c);t++)gen(c+1,h|((u64)t<<(4*c)));};gen(0,0);sit=spc.emplace(g,sp).first;}
      for(u64 h:sit->second){u64 h2=g-h;F z;for(size_t b=0;b<f.size();b++)if(b!=a)z.push_back(f[b]);if(gs(h)>=2)z.push_back(h);if(gs(h2)>=2)z.push_back(h2);sort(z.begin(),z.end());
        int jz=-1;{auto it=ix.find(hf(z));if(it!=ix.end())for(int j:it->second)if(D[j]==z){jz=j;break;}}if(jz<0)die("cover not in D");AD.push_back({(int)i,jz,1});icv.push_back(((u64)q[i]<<32)|(u64)q[jz]);}}}
  sort(icv.begin(),icv.end());icv.erase(unique(icv.begin(),icv.end()),icv.end());for(u64 x:icv)AI.push_back({(int)(x>>32),(int)(x&0xffffffff),1});
  {sort(AD.begin(),AD.end());AD.erase(unique(AD.begin(),AD.end()),AD.end());}
  int nI=ck.size(),nD=D.size();o.nI=nI;o.nD=nD;o.hI=wl(nI,AI,1);
  vector<array<int,3>>A2=AD;for(int i=0;i<nD;i++)A2.push_back({i,nD+q[i],2});o.hD=wl(nD+nI,A2,1);if(capI){capI->N=nI;capI->A=AI;capD->N=nD+nI+1;capD->A=A2;for(int i=0;i<nD;i++)if(D[i].size()==1)capD->A.push_back({i,nD+nI,3});return o;}
  // canonical type
  Can C;C.p=&p;C.R=&R;C.Fb=&Fb;vector<u64>h(d);for(int c=0;c<d;c++)h[c]=mx(p.m[c]);vector<int>path;C.search(h,path);
  u64 a=1,b=2;for(u64 x:C.best){a=mx(a^x);b=mx(b*3+x);}o.th[0]=a;o.th[1]=b;if(fullform){string z;for(u64 x:C.best){char t[20];snprintf(t,20,"%llx,",x);z+=t;}printf("%d|%016llx%016llx|%s\n",p.n,a,b,z.c_str());}return o;}
static void pr(const P&p,const Out&o,const string&ref){printf("%d|%016llx%016llx|%016llx|%016llx|%ld|%ld|%d|%s\n",p.n,o.th[0],o.th[1],o.hI,o.hD,o.nI,o.nD,o.nR,ref.c_str());}
// explicit isomorphism test of labelled digraphs: refinement + complete backtracking, mapping verified arc by arc
static bool isoG(const Gr&a,const Gr&b){if(a.N!=b.N||a.A.size()!=b.A.size())return false;int N=a.N;
  auto adj=[&](const Gr&g){vector<vector<pair<int,int>>>o(N);for(auto&e:g.A){o[e[0]].push_back({e[2],e[1]});o[e[1]].push_back({-e[2],e[0]});}return o;};
  auto oa=adj(a),ob=adj(b);set<array<int,3>>Bs(b.A.begin(),b.A.end());
  auto round=[&](const vector<vector<pair<int,int>>>&o,const vector<u64>&h){vector<u64>t(N);for(int i=0;i<N;i++){u64 s=0;for(auto&e:o[i])s+=mx(h[e.second]*31+(u64)(e.first+7));t[i]=mx(h[i]^mx(s));}return t;};
  auto ms=[&](vector<u64>h){sort(h.begin(),h.end());return h;};
  function<bool(vector<u64>,vector<u64>)>rec=[&](vector<u64>h1,vector<u64>h2)->bool{
    for(;;){if(ms(h1)!=ms(h2))return false;auto q=ms(h1);size_t c=unique(q.begin(),q.end())-q.begin();h1=round(oa,h1);h2=round(ob,h2);auto z=ms(h1);if((size_t)(unique(z.begin(),z.end())-z.begin())==c)break;}
    if(ms(h1)!=ms(h2))return false;map<u64,vector<int>>c1,c2;for(int i=0;i<N;i++){c1[h1[i]].push_back(i);c2[h2[i]].push_back(i);}
    u64 pick=0;size_t bl=0;for(auto&kv:c1)if(kv.second.size()>1&&(bl==0||kv.second.size()<bl)){bl=kv.second.size();pick=kv.first;}
    if(!bl){vector<int>p(N);for(int i=0;i<N;i++)p[i]=c2[h1[i]][0];for(auto&e:a.A)if(!Bs.count({p[e[0]],p[e[1]],e[2]}))return false;return true;}
    int v=c1[pick][0];for(int w:c2[pick]){auto g1=h1,g2=h2;g1[v]=mx(pick^0x4242);g2[w]=mx(pick^0x4242);if(rec(g1,g2))return true;}return false;};
  return rec(vector<u64>(N,1),vector<u64>(N,1));}
static vector<string>splitb(const string&s){vector<string>f;size_t a=0,b;while((b=s.find('|',a))!=string::npos){f.push_back(s.substr(a,b-a));a=b+1;}f.push_back(s.substr(a));return f;}
static P loadP(const vector<string>&f,int r,int&nR){
      P p;p.r=r;{stringstream ss(f[0]);int x;while(ss>>x)p.m.push_back(x);}p.d=p.m.size();p.n=accumulate(p.m.begin(),p.m.end(),0);p.k=p.n-r;
      vector<vector<i64>>rows;{stringstream ss(f[1]);string t;while(getline(ss,t,';')){stringstream z(t);vector<i64>v;i64 x;while(z>>x)v.push_back(x);if(!v.empty())rows.push_back(v);}}
      {stringstream ss(f[2]);u64 g;while(ss>>g)p.E.push_back(g);sort(p.E.begin(),p.E.end());}
      nR=atoi(f[4].c_str());
      // generic point of ker(rows): rational RREF, then packed free coordinates (independent of core.h)
      int d=p.d;
      vector<vector<i128>>Mx;for(auto&v:rows){vector<i128>w(v.begin(),v.end());Mx.push_back(w);}
      // fraction-free Gauss-Jordan
      vector<int>pc;int rr=0;for(int c=0;c<d&&rr<(int)Mx.size();c++){int pi=-1;for(int i=rr;i<(int)Mx.size();i++)if(Mx[i][c]){pi=i;break;}if(pi<0)continue;swap(Mx[pi],Mx[rr]);
        for(int i=0;i<(int)Mx.size();i++)if(i!=rr&&Mx[i][c]){i128 a=Mx[rr][c],b=Mx[i][c];for(int j=0;j<d;j++)Mx[i][j]=a*Mx[i][j]-b*Mx[rr][j];i128 g=0;for(int j=0;j<d;j++){i128 x=Mx[i][j]<0?-Mx[i][j]:Mx[i][j];while(x){i128 t=g%x;g=x;x=t;}}if(g>1)for(int j=0;j<d;j++)Mx[i][j]/=g;}
        pc.push_back(c);rr++;}
      if(rr!=(int)rows.size())die("rank");vector<int>fr;for(int c=0;c<d;c++)if(find(pc.begin(),pc.end(),c)==pc.end())fr.push_back(c);
      // basis vector for free f: x_f = L, x_pc[i] = -L*M[i][f]/M[i][pc[i]]
      int dim=fr.size();int bits=min(40,124/dim);p.val.assign(d,0);
      for(int t=0;t<dim;t++){int f0=fr[t];i128 L=1;for(int i=0;i<rr;i++)if(Mx[i][f0]){i128 a=Mx[i][pc[i]],b=Mx[i][f0];i128 x=a<0?-a:a,y=b<0?-b:b;while(y){i128 z=x%y;x=y;y=z;}i128 need=(a<0?-a:a)/x;i128 g=L,h=need;while(h){i128 z=g%h;g=h;h=z;}L=L/g*need;}
        for(int c=0;c<d;c++){i128 v=0;if(c==f0)v=L;else{auto it=find(pc.begin(),pc.end(),c);if(it!=pc.end()){int i=it-pc.begin();v=-L*Mx[i][f0]/Mx[i][c];}}
          i128 av=v<0?-v:v;if(av*p.n*13>=((i128)1<<(bits-1)))die("pack");p.val[c]+=v*((i128)1<<(bits*t));}}
      // also check the witness x satisfies the rows
      {stringstream ss(f[3]);vector<i64>x;i64 v;while(ss>>v)x.push_back(v);for(auto&w:rows){i128 s=0;for(int j=0;j<d;j++)s+=(i128)w[j]*x[j];if(s)die("witness");}}
  return p;}
int main(int ac,char**av){
  if(av[1][0]=='c'){ // certify: av[2]=r; stdin: groups, one per line, members "statefile:lineno" (same interval invariant)
    int r=atoi(av[2]);vector<vector<pair<string,long>>>G;map<string,map<long,string>>need;char buf[1<<16];
    string gl;while(getline(cin,gl)){stringstream ss(gl);string t;vector<pair<string,long>>g;while(ss>>t){size_t c=t.rfind(':');g.push_back({t.substr(0,c),atol(t.c_str()+c+1)});need[g.back().first][g.back().second]="";}G.push_back(g);}
    for(auto&kv:need){FILE*f=fopen(kv.first.c_str(),"r");if(!f)die("open");long ln=0;while(fgets(buf,sizeof buf,f)){ln++;auto it=kv.second.find(ln);if(it!=kv.second.end())it->second=buf;}fclose(f);}
    long nb=0,ncl=0,bad=0;for(auto&g:G){vector<Gr>I(g.size()),D(g.size());
      for(size_t i=0;i<g.size();i++){int nR;string&ln=need[g[i].first][g[i].second];if(ln.empty())die("line");auto f=splitb(ln);P p=loadP(f,r,nR);capI=&I[i];capD=&D[i];analyse(p);capI=capD=nullptr;}
      vector<int>rep;for(size_t i=0;i<g.size();i++){bool f=false;for(int j:rep)if(isoG(D[j],D[i])){f=true;break;}if(!f)rep.push_back(i);}
      nb++;ncl+=rep.size();
      for(size_t x=0;x<rep.size();x++)for(size_t y=x+1;y<rep.size();y++)if(isoG(I[rep[x]],I[rep[y]])){bad++;printf("COUNTEREXAMPLE %s:%ld %s:%ld\n",g[rep[x]].first.c_str(),g[rep[x]].second,g[rep[y]].first.c_str(),g[rep[y]].second);}
      if(rep.size()>1){printf("SPLIT");for(int j:rep)printf(" %s:%ld",g[j].first.c_str(),g[j].second);printf("\n");}}
    printf("groups %ld diagram classes %ld counterexamples %ld\n",nb,ncl,bad);return 0;}
  if(av[1][0]=='s'||av[1][0]=='h'||av[1][0]=='f'){countonly=av[1][0]=='h';fullform=av[1][0]=='f';int r=atoi(av[2]);char buf[1<<16];long ln=0;
    while(fgets(buf,sizeof buf,stdin)){ln++;string s(buf);vector<string>f;size_t a=0,b;while((b=s.find('|',a))!=string::npos){f.push_back(s.substr(a,b-a));a=b+1;}f.push_back(s.substr(a));
      int nR;P p=loadP(f,r,nR);
      Out o=analyse(p);if(!o.ok)die("state is not reduced sum-free");if(o.nR!=nR)die("number of realizations differs");if(!countonly&&!fullform)pr(p,o,to_string(ln));}
    fprintf(stderr,"states %ld, with a collision of the 64-bit lookup hash of interval classes %ld\n",ln,ncoll);
  } else { // brute force
    int r=atoi(av[2]),n=atoi(av[3]),V=atoi(av[4]);int k=n-r;long cntp=0;
    vector<int>w;function<void(int)>gw=[&](int lo){if((int)w.size()==n){
        vector<int>cols;for(int x:w)if(cols.empty()||cols.back()!=x)cols.push_back(x);P p;p.r=r;p.n=n;p.k=k;p.d=cols.size();
        for(int c:cols){p.m.push_back(count(w.begin(),w.end(),c));p.val.push_back(c);}
        // all partitions into k classes of size>=2; y = sums; dedupe y
        set<vector<int>>ys;vector<u64>cur;function<void(u64,int)>pp=[&](u64 rem,int left){if(!rem){if(!left){vector<int>y;for(u64 g:cur)y.push_back((int)p.sg(g));sort(y.begin(),y.end());
              if(ys.insert(y).second){p.E=cur;sort(p.E.begin(),p.E.end());Out o=analyse(p);if(o.ok){cntp++;string ref;for(int x:w)ref+=to_string(x)+" ";ref+="/";for(int x:y)ref+=" "+to_string(x);pr(p,o,ref);}}}return;}
            if(!left||gs(rem)<2*left)return;int c0=0;while(!ct(rem,c0))c0++;
            function<void(int,u64)>gen=[&](int c,u64 g){if(c==p.d){if(gs(g)>=2&&gs(rem-g)>=2*(left-1)){cur.push_back(g);pp(rem-g,left-1);cur.pop_back();}return;}
              int lo=c==c0?1:0;for(int t=lo;t<=ct(rem,c);t++)gen(c+1,g|((u64)t<<(4*c)));};gen(0,0);};
        pp(p.Wc(),k);return;}
      for(int x=lo;x<=V;x++){w.push_back(x);gw(x);w.pop_back();}};
    gw(1);fprintf(stderr,"brute r=%d n=%d V=%d pairs=%ld\n",r,n,V,cntp);}
}
