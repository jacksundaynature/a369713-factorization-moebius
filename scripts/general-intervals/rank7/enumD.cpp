// Enumeration of the reduced sum-free pairs of rank r with |W| = n that have an element t of type Delta (c^3xe, x+e=2c) without a cover or
// group that forces its mark (see PROOF.md).  Made from enum6.cpp: other start states and the test "hasfree"; the steps are unchanged.
// core.h is ../rank6/core.h.  usage: enumD r n FILE threads [dmin dmax] [seconds] [r]
#include "core.h"
#include <deque>
struct St{int mi;Space S;Fam E;};
static vector<vector<int>>ms;static mutex qmu,fmu;static condition_variable cv;static vector<St>stk;static int busy=0;static FILE*fo;static atomic<bool>stopf(false);
static const int SH=256;static mutex smu[SH];static vector<unordered_set<string>>seen(SH);
static string keystr(const vector<int>&k){return string((const char*)k.data(),k.size()*sizeof(int));}
static atomic<long>nst(0),nlp(0),ncan(0),nraw(0),ndrop(0);static long cd[13][12];static double tdeadline=1e18;static auto t0=chrono::steady_clock::now();
static double now(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
static const u64 P=(1ULL<<61)-1;static inline u64 mm(u64 a,u64 b){u128 t=(u128)a*b;u64 r=(u64)(t&P)+(u64)(t>>61);return r>=P?r-P:r;}
static u64 pw(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mm(r,a);a=mm(a,a);e>>=1;}return r;}
static inline u64 md(i64 v){v%=(i64)P;return v<0?v+P:v;}
static atomic<long>npr1(0),npr2(0);
// candidates for t: c, x<e with x+e=2c in V, c^3xe in W, {cc,cxe} and {ccc,xe} below a realization, 2c and 3c in y, c^2xe not a group
struct Tc{int c,x,e;u64 co;};
static vector<Tc>cands(Ctx&C,const Info&I,const Fam&E){vector<Tc>o;int d=C.d;auto y=C.sums(E);auto hasM=[&](u64 g){return binary_search(I.M.begin(),I.M.end(),g);};
  for(int c=0;c<d;c++)if(C.m[c]>=3){i128 v=C.val[c];if(!binary_search(y.begin(),y.end(),2*v)||!binary_search(y.begin(),y.end(),3*v))continue;
    for(int x=0;x<d;x++)for(int e=x+1;e<d;e++)if(x!=c&&e!=c&&C.val[x]+C.val[e]==2*v){u64 u=1ULL<<(4*c),xe=(1ULL<<(4*x))|(1ULL<<(4*e));if(hasM(2*u+xe)||!hasM(3*u)||!hasM(xe)||!hasM(u+xe)||!hasM(2*u))continue;o.push_back({c,x,e,3*u+xe});}}
  return o;}
// is there a candidate t in the interval none of whose covers merges 2c or 3c with something, or two values of W0 other than c,c to 2c ?  (D needed)
static bool hasfree(Ctx&C,const Info&I,const Fam&E){for(auto&t:cands(C,I,E)){u64 u=1ULL<<(4*t.c),xe=t.co-3*u;i128 v=C.val[t.c];Fam f1{2*u,u+xe},f2{3*u,xe};sort(f1.begin(),f1.end());sort(f2.begin(),f2.end());
    if(!binary_search(I.D.begin(),I.D.end(),f1)||!binary_search(I.D.begin(),I.D.end(),f2))continue;
    // a cover z of t has content c^3xe+w (kind ii), c^3xe (iii), c^3xe+u+v (i)
    bool bad=false;for(auto&f:I.D){int rk=0;u64 co=0;for(u64 g:f){rk+=gsize(g)-1;co+=g;}if(rk!=4||!contains(co,t.co))continue;u64 re=co-t.co;int k=gsize(re);auto s=C.sums(f);
      if(k==0){if(f.size()==1){bad=true;break;}}                                   // {5c}
      else if(k==1){if(f.size()!=2)continue;i128 w=C.sig(re);for(int q=2;q<=3;q++){vector<i128>a{q*v+w,(5-q)*v};sort(a.begin(),a.end());if(a==s)bad=true;}if(bad)break;}
      else if(k==2&&f.size()==3&&C.sig(re)==2*v&&re!=2*u){vector<i128>a{2*v,2*v,3*v};sort(a.begin(),a.end());if(a==s){bad=true;break;}}}
    if(!bad)return true;}
  return false;}
struct W{vector<Ctx>C;W():C(ms.size()){for(size_t i=0;i<ms.size();i++)C[i].init(ms[i]);}
  void push(int mi,const Space&S,const Fam&E,vector<St>&out){Ctx&c=C[mi];Info I;ncan++;if(!c.info(S,E,I,false))return;if(cands(c,I,E).empty()){npr1++;return;}Ctx::Can K;c.canon(S,I,K);K.best.push_back(mi);string h=keystr(K.best);int s=(int)(std::hash<string>()(h)%SH);
    {lock_guard<mutex>l(smu[s]);if(!seen[s].insert(std::move(h)).second)return;}out.push_back({mi,S,E});}
  void step(const St&s,vector<St>&out){Ctx&C=this->C[s.mi];int d=C.d;Info I;if(!C.info(s.S,s.E,I,true))die("info");if(!hasfree(C,I,s.E)){npr2++;return;}nst++;
    {vector<i64>x;if(!lp(s.S,d,&x))die("lp2");string o;for(int v:C.m)o+=to_string(v)+" ";o+="|";for(int q=0;q<s.S.k;q++){for(int j=0;j<d;j++)o+=" "+to_string(s.S.rows[q][j]);o+=" ;";}o+="|";for(u64 g:s.E)o+=" "+to_string(g);o+="|";for(i64 v:x)o+=" "+to_string(v);
     o+="| "+to_string(I.R.size())+"\n";lock_guard<mutex>l(fmu);fputs(o.c_str(),fo);cd[d][s.S.k]++;}
    if(d-s.S.k<=1)return;
    unordered_set<Space,HSp>loc;
    // (a)
    if(k_>1){vector<Perm>G;{Ctx::Can K;C.canon(s.S,I,K);set<Perm>A;Perm e{};for(int c=0;c<d;c++)e[c]=c;A.insert(e);vector<Perm>q{e};
        while(!q.empty()&&A.size()<=50000){Perm x=q.back();q.pop_back();for(auto&g:K.aut){Perm y{};for(int c=0;c<d;c++)y[c]=g[x[c]];if(A.insert(y).second)q.push_back(y);}}
        if(A.size()>50000)A={e}; // too large: no orbit reduction (sound)
        for(auto&a:A){Fam f;for(u64 g:s.E)f.push_back(C.pg(g,a.data()));sort(f.begin(),f.end());if(f==s.E)G.push_back(a);}}
      // sm = multiset of sums of the groups chosen so far; mixed = reached with two different multisets.
      // H is already a realization iff its multiset of sums is that of E; such H give no step.
      struct N{Space Z;u64 rem;vector<Perm>G;vector<i128>sm;bool mixed;};vector<N>lev;lev.push_back({s.S,C.W,G,{},false});
      auto sE=C.sums(s.E);auto with=[&](vector<i128>v,u64 g){i128 z=C.sig(g);v.insert(lower_bound(v.begin(),v.end(),z),z);return v;};
      for(int i=0;i+1<k_;i++){vector<N>nx;unordered_map<u64,vector<int>>ix;u64 e=s.E[i];
        for(auto&a:lev){vector<Perm>Ge;for(auto&p:a.G)if(C.pg(e,p.data())==e)Ge.push_back(p);int left=k_-i-1;unordered_set<u64>done;
          for(u64 g:C.sub.groups(a.rem)){if(gsize(a.rem)-gsize(g)<2*left)continue;
            if(Ge.size()>1){if(done.count(g))continue;for(auto&p:Ge)done.insert(C.pg(g,p.data()));}
            Row v{};int p=0,q=0;for(int c=0;c<d;c++){v[c]=cnt(g,c)-cnt(e,c);if(v[c]>0)p+=v[c];else q-=v[c];}
            if((p||q)&&(p<2||q<2))continue; // g=e+x, or a colour against a colour or a group
            N b;b.Z=a.Z;b.rem=a.rem-g;b.sm=with(a.sm,g);b.mixed=a.mixed;if(p&&addrow(b.Z,v)&&!quick(b.Z,d))continue;
            u64 hh=mix(hsp(b.Z)^mix(b.rem));bool dup=false;auto&L=ix[hh];for(int j:L)if(nx[j].rem==b.rem&&nx[j].Z==b.Z){if(b.mixed||nx[j].sm!=b.sm)nx[j].mixed=true;dup=true;break;}if(dup)continue;L.push_back(nx.size());
            if(Ge.size()>1){for(auto&p:Ge)if(C.pg(g,p.data())==g)b.G.push_back(p);}nx.push_back(std::move(b));}}
        lev.swap(nx);}
      for(auto&a:lev){Row v{};int p=0;for(int c=0;c<d;c++){v[c]=cnt(a.rem,c)-cnt(s.E[k_-1],c);if(v[c]>0)p+=v[c];}if(p&&addrow(a.Z,v))die("last class relation is not implied");if(a.Z.k>s.S.k&&(a.mixed||with(a.sm,a.rem)!=sE))loc.insert(a.Z);}}
    // (b)
    {unordered_map<u64,vector<const Fam*>>by;for(auto&f:I.D){if(f.size()<2)continue;int rk=0;u64 c=0;for(u64 g:f){rk+=gsize(g)-1;c+=g;}if(rk>=3&&rk<r_)by[c|((u64)f.size()<<56)].push_back(&f);}
      for(auto&kv:by){auto&L0=kv.second;vector<const Fam*>L;set<vector<i128>>vs;for(auto*f:L0)if(vs.insert(C.sums(*f)).second)L.push_back(f);
        for(size_t i=0;i<L.size();i++)for(size_t j=i+1;j<L.size();j++){const Fam&a=*L[i],&b=*L[j];int t=a.size();Row dv[6][6];bool ok[6][6];if(t>6)die("t");
          for(int x=0;x<t;x++)for(int y=0;y<t;y++){Row v{};int p=0,q=0;for(int c=0;c<d;c++){v[c]=cnt(a[x],c)-cnt(b[y],c);if(v[c]>0)p+=v[c];else q-=v[c];}dv[x][y]=v;ok[x][y]=!((p||q)&&(p<2||q<2));}
          bool used[6]={0};function<void(int,const Space&)>rec=[&](int x,const Space&Z){if(x==t-1){for(int y=0;y<t;y++)if(!used[y]){if(!ok[x][y])return;Space Y=Z;if(addrow(Y,dv[x][y]))die("b last");}
              if(Z.k>s.S.k)loc.insert(Z);return;}
            for(int y=0;y<t;y++)if(!used[y]&&ok[x][y]){if(y&&b[y]==b[y-1]&&!used[y-1])continue;Space Y=Z;if(addrow(Y,dv[x][y])&&!quick(Y,d))continue;used[y]=1;rec(x+1,Y);used[y]=0;}};
          rec(0,s.S);}}}
    nraw+=loc.size();
    vector<const Space*>ch;for(auto&z:loc)ch.push_back(&z);sort(ch.begin(),ch.end(),[](const Space*a,const Space*b){if(a->k!=b->k)return a->k<b->k;return memcmp(a->rows,b->rows,a->k*sizeof(Row))<0;});
    // keep only inclusion-minimal children; one-step children are stored by their extra row
    vector<Row>one;vector<const Space*>low;
    for(auto*z:ch){if(z->k==s.S.k+1){for(int q=0;q<z->k;q++)if(!inspace(s.S,z->rows[q])){one.push_back(z->rows[q]);break;}}
      else{ // random point of z^perp mod P, exact confirmation on a hit
        u64 pt[12];u64 rs=hsp(*z);bool ip[12]={0};for(int q=0;q<z->k;q++)ip[piv(z->rows[q])]=true;for(int j=0;j<d;j++)if(!ip[j])pt[j]=(rs=mix(rs))%P;
        for(int q=0;q<z->k;q++){const Row&R=z->rows[q];int p=piv(R);u64 t=0;for(int j=0;j<d;j++)if(j!=p&&R[j]){t+=mm(md(R[j]),pt[j]);if(t>=P)t-=P;}t=t?P-t:0;pt[p]=R[p]==1?t:mm(t,pw(R[p],P-2));}
        bool drop=false;for(auto&u:one){u64 t=0;for(int j=0;j<d;j++)if(u[j]){t+=mm(md(u[j]),pt[j]);if(t>=P)t-=P;}if(!t&&inspace(*z,u)){drop=true;break;}}
        if(!drop)for(auto*w:low){if(w->k>=z->k)break;bool in=true;for(int q=0;q<w->k&&in;q++){u64 t=0;const Row&u=w->rows[q];for(int j=0;j<d;j++)if(u[j]){t+=mm(md(u[j]),pt[j]);if(t>=P)t-=P;}if(t)in=false;}
          if(in){for(int q=0;q<w->k&&in;q++)in=inspace(*z,w->rows[q]);if(in){drop=true;break;}}}
        if(drop){ndrop++;continue;}low.push_back(z);}
      if(!quick(*z,d))continue;nlp++;if(!lp(*z,d))continue;push(s.mi,*z,s.E,out);}
  }
  void work(){vector<St>out;for(;;){St s;{unique_lock<mutex>l(qmu);for(auto&x:out)stk.push_back(std::move(x));if(!out.empty())cv.notify_all();out.clear();
        for(;;){if(stopf)return;if(!stk.empty())break;if(!busy){cv.notify_all();return;}cv.wait(l);}s=std::move(stk.back());stk.pop_back();busy++;}
      step(s,out);{lock_guard<mutex>l(qmu);busy--;if(!busy)cv.notify_all();}if(now()>tdeadline){stopf=true;cv.notify_all();}
      }}
};
static void mults(int dmin,int dmax){
  function<void(int,int,vector<int>&)>pp=[&](int rem,int mx,vector<int>&c){if(!rem){if((int)c.size()>=dmin&&(int)c.size()<=dmax)ms.push_back(c);return;}for(int a=min(rem,mx);a>=1;a--){c.push_back(a);pp(rem-a,a,c);c.pop_back();}};vector<int>c;pp(n_,n_,c);}
static void parse(const string&ln,St&st,const map<vector<int>,int>&mid){vector<string>f;size_t a=0,b;while((b=ln.find('|',a))!=string::npos){f.push_back(ln.substr(a,b-a));a=b+1;}f.push_back(ln.substr(a));
  if(f.size()<3)die("state line");auto nums=[](const string&t){vector<i64>v;const char*p=t.c_str();for(;;){char*e;i64 x=strtoll(p,&e,10);if(e==p)break;v.push_back(x);p=e;}return v;};
  auto w=nums(f[0]);vector<int>m(w.begin(),w.end());st.mi=mid.at(m);size_t d=m.size();st.S=Space();
  {size_t a=0,b;while((b=f[1].find(';',a))!=string::npos){auto v=nums(f[1].substr(a,b-a));a=b+1;if(v.size()!=d)die("row length");Row r{};for(size_t j=0;j<d;j++)r[j]=v[j];st.S.rows[st.S.k++]=r;}}
  st.E.clear();for(i64 g:nums(f[2]))st.E.push_back(g);}
static int keymode(int dmin,int dmax){mults(dmin,dmax);map<vector<int>,int>mid;for(size_t i=0;i<ms.size();i++)mid[ms[i]]=i;W w;char buf[1<<16];
  while(fgets(buf,sizeof buf,stdin)){St s;parse(buf,s,mid);Info I;if(!w.C[s.mi].info(s.S,s.E,I,false))die("not admissible");Ctx::Can K;w.C[s.mi].canon(s.S,I,K);
    string o;for(int x:ms[s.mi])o+=to_string(x)+" ";o+="/";for(int x:K.best)o+=" "+to_string(x);puts(o.c_str());}
  return 0;}
int main(int ac,char**av){if(ac==6&&av[1][0]=='K'){r_=atoi(av[2]);n_=atoi(av[3]);k_=n_-r_;return keymode(atoi(av[4]),atoi(av[5]));}
  r_=atoi(av[1]);n_=atoi(av[2]);k_=n_-r_;bool resume=ac>8&&av[8][0]=='r';fo=fopen(av[3],resume?"a":"w");int th=atoi(av[4]);int dmin=ac>5?atoi(av[5]):1,dmax=ac>6?atoi(av[6]):12;if(ac>7)tdeadline=atof(av[7]);
  mults(dmin,dmax);
  if(!resume){W w;for(size_t i=ms.size();i-->0;){const auto&m=ms[i];int d=m.size();for(int c=0;c<d;c++)if(m[c]>=3)for(int x=0;x<d;x++)for(int e=x+1;e<d;e++)if(x!=c&&e!=c){
      vector<int>m0=m;m0[c]-=3;m0[x]--;m0[e]--;set<Fam>s;Fam cur;setparts(m0,k_-2,cur,s,d);u64 u=1ULL<<(4*c),xe=(1ULL<<(4*x))|(1ULL<<(4*e));Space V;Row q{};q[c]=-2;q[x]=1;q[e]=1;addrow(V,q);
      for(auto E:s){E.push_back(2*u);E.push_back(u+xe);sort(E.begin(),E.end());w.push(i,V,E,stk);}}}}
  else{ // checkpoint: processed states (the output file) and the saved stack; both go into the seen set, only the stack is pushed
    W w;map<vector<int>,int>mid;for(size_t i=0;i<ms.size();i++)mid[ms[i]]=i;
    vector<St>tmp;char buf[1<<16];long np=0,ns=0;{FILE*f=fopen(av[3],"r");while(fgets(buf,sizeof buf,f)){St st;parse(buf,st,mid);w.push(st.mi,st.S,st.E,tmp);np++;}fclose(f);}
    size_t ntmp=tmp.size();nst=0;tmp.clear();string sf=string(av[3])+".stack";{FILE*f=fopen(sf.c_str(),"r");while(fgets(buf,sizeof buf,f)){St st;parse(buf,st,mid);w.push(st.mi,st.S,st.E,stk);ns++;}fclose(f);}
    printf("resume: processed %ld (distinct keys %zu), stack %ld\n",np,ntmp,ns);if((long)ntmp!=np||(long)stk.size()!=ns){fprintf(stderr,"np=%ld tmp=%zu ns=%ld stk=%zu\n",np,ntmp,ns,stk.size());die("checkpoint keys not distinct");}}
  printf("start states %zu\n",stk.size());fflush(stdout);
  vector<thread>T;for(int i=0;i<th;i++)T.emplace_back([&]{W w;w.work();});
  thread mon([&]{long a=0,b=0;double nx=30;for(;;){usleep(200000);{lock_guard<mutex>l(qmu);if(stopf||(stk.empty()&&!busy))return;}
      if(now()>nx){nx+=30;long s=nst,c=ncan;size_t left;{lock_guard<mutex>l(qmu);left=stk.size();}fprintf(stderr,"t=%.0f states=%ld canon=%ld new/canon(last)=%.4f stack=%zu\n",now(),s,c,(double)(s-a)/max(1L,c-b),left);a=s;b=c;}}});
  for(auto&t:T)t.join();mon.join();fclose(fo);
  {string sf=string(av[3])+".stack";FILE*f=fopen(sf.c_str(),"w");for(auto&s:stk){string o;for(int v:ms[s.mi])o+=to_string(v)+" ";o+="|";for(int q=0;q<s.S.k;q++){for(size_t j=0;j<ms[s.mi].size();j++)o+=" "+to_string(s.S.rows[q][j]);o+=" ;";}o+="|";for(u64 g:s.E)o+=" "+to_string(g);o+="|\n";fputs(o.c_str(),f);}fclose(f);}
  printf("pruned %ld %ld\n",npr1.load(),npr2.load());printf("r=%d n=%d d=%d..%d %s states=%ld left=%zu raw=%ld dropped=%ld lps=%ld canon=%ld sec=%.1f\n",r_,n_,dmin,dmax,stopf?"STOPPED":"DONE",nst.load(),stk.size(),nraw.load(),ndrop.load(),nlp.load(),ncan.load(),now());
  for(int d=1;d<=12;d++){long t=0;for(int k=0;k<12;k++)t+=cd[d][k];if(t){printf(" d=%d:",d);for(int k=0;k<d;k++)printf(" %ld",cd[d][k]);printf("  total %ld\n",t);}}}
