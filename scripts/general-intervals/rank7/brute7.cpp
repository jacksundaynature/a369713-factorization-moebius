// Numerical search, without the enumeration: W = c^3xe + W0 with values 1..V, y = {2c,3c} + y0.  brute7 r V part parts [probability]
// Prints "n|type hash" for each reduced sum-free pair with an element of type Delta that is unprotected by the definition (group c^2xe; intervals of the covers against C1..C5).
#include "base.h"
#include <random>
struct Po{int N;vector<vector<int>>dn,up;}; // poset by covers; arcs go from the larger element to the smaller
static Po mk(int N,const vector<array<int,3>>&A){Po p;p.N=N;p.dn.resize(N);p.up.resize(N);for(auto&a:A){p.dn[a[0]].push_back(a[1]);p.up[a[1]].push_back(a[0]);}return p;}
static Gr lower(const Po&p,int z){vector<int>id(p.N,-1),st{z};id[z]=0;for(size_t i=0;i<st.size();i++)for(int w:p.dn[st[i]])if(id[w]<0){id[w]=st.size();st.push_back(w);}
  Gr g;g.N=st.size();for(int v:st)for(int w:p.dn[v])g.A.push_back({id[v],id[w],1});return g;}
// plain backtracking: is there an isomorphism g -> h? (levels = longest chain to the bottom; order by levels, all arcs checked)
static long autos(const Gr&g,const Gr&h,bool count){if(g.N!=h.N||g.A.size()!=h.A.size())return 0;int N=g.N;vector<vector<char>>a(N,vector<char>(N)),b=a;for(auto&e:g.A)a[e[0]][e[1]]=1;for(auto&e:h.A)b[e[0]][e[1]]=1;
  auto key=[&](const vector<vector<char>>&m){vector<int>l(N,0);for(int t=0;t<N;t++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(m[i][j])l[i]=max(l[i],l[j]+1);vector<array<int,3>>k(N);for(int i=0;i<N;i++){int u=0,d=0;for(int j=0;j<N;j++){d+=m[i][j];u+=m[j][i];}k[i]={l[i],d,u};}return k;};
  auto ka=key(a),kb=key(b);{auto x=ka,y=kb;sort(x.begin(),x.end());sort(y.begin(),y.end());if(x!=y)return 0;}vector<int>o(N);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int i,int j){return ka[i]<ka[j];});
  vector<int>f(N,-1);vector<char>us(N,0);long c=0;function<bool(int)>rec=[&](int i){if(i==N){c++;return !count;}int v=o[i];for(int w=0;w<N;w++)if(!us[w]&&ka[v]==kb[w]){bool ok=true;for(int j=0;j<i&&ok;j++){int u=o[j];ok=a[v][u]==b[w][f[u]]&&a[u][v]==b[f[u]][w];}if(!ok)continue;f[v]=w;us[w]=1;if(rec(i+1))return true;us[w]=0;}return false;};
  rec(0);return c;}
// automorphism of the interval with t->t, m->b: refinement and complete backtracking, arcs verified (as isoG)
struct AutS{int N;const Po&p;vector<vector<char>>*adj=nullptr;set<pair<int,int>>S;long nodes=0;AutS(const Po&q):N(q.N),p(q){for(int i=0;i<N;i++)for(int j:p.dn[i])S.insert({i,j});}
  void round(vector<u64>&h){vector<u64>t(N);for(int i=0;i<N;i++){u64 a=0,b=0;for(int j:p.dn[i])a+=mx(h[j]*31+1);for(int j:p.up[i])b+=mx(h[j]*31+2);t[i]=mx(h[i]^mx(a*3+mx(b)));}h.swap(t);}
  static vector<u64>so(vector<u64>h){sort(h.begin(),h.end());return h;}
  bool rec(vector<u64>x,vector<u64>y){nodes++;for(;;){auto q=so(x);if(q!=so(y))return false;size_t c=ndist(q);if(c==(size_t)N)break;round(x);round(y);if(ndist(x)==c){if(so(x)!=so(y))return false;break;}}
    unordered_map<u64,vector<int>>a,b;for(int i=0;i<N;i++){a[x[i]].push_back(i);b[y[i]].push_back(i);}int v=-1;size_t bl=0;for(int i=0;i<N;i++){size_t s=a[x[i]].size();if(s>1&&(!bl||s<bl)){bl=s;v=i;}}
    if(v<0){for(auto&e:S)if(!S.count({b[x[e.first]][0],b[x[e.second]][0]}))return false;return true;}
    for(int w:b[x[v]]){auto g=x,h=y;g[v]=h[w]=mx(x[v]^0x4242);if(rec(g,h))return true;}return false;}
  bool find(int t,int m,int b){vector<u64>x(N,1),y(N,1);x[t]=y[t]=2;x[m]=3;y[b]=3;return rec(x,y);}};
static P num(vector<pair<int,int>>w,vector<vector<int>>E){P p;p.d=w.size();p.n=0;for(auto&a:w){p.m.push_back(a.second);p.val.push_back(a.first);p.n+=a.second;}for(auto&g:E){u64 z=0;for(int v:g)for(int c=0;c<p.d;c++)if(w[c].first==v)z+=1ULL<<(4*c);p.E.push_back(z);}sort(p.E.begin(),p.E.end());p.k=E.size();p.r=p.n-p.k;return p;}
static Gr whole(P p){Cap c;cap=&c;Out o=analyse(p);cap=nullptr;if(!o.ok)die("reference pair");Gr g;g.N=c.nI;g.A=c.AI;return g;}
static string mul(u64 g,const vector<i64>&x){string s;for(size_t c=0;c<x.size();c++)for(int t=0;t<ct(g,c);t++)s+=(s.empty()?"":",")+to_string(x[c]);return s;}
// positive integers with the same type: same numbers of realizations and of interval elements at a point of V^perp
static vector<i64> integers(const P&p,const vector<string>&f,const Out&o0,u64 seed){int d=p.d;vector<vector<i64>>rows;{stringstream ss(f[1]);string t;while(getline(ss,t,';')){stringstream z(t);vector<i64>v;i64 x;while(z>>x)v.push_back(x);if(!v.empty())rows.push_back(v);}}
  vector<i64>w;{stringstream ss(f[3]);i64 v;while(ss>>v)w.push_back(v);}
  vector<int>piv;for(auto&r:rows){int j=0;while(!r[j])j++;piv.push_back(j);}vector<vector<i64>>B;for(int j=0;j<d;j++)if(find(piv.begin(),piv.end(),j)==piv.end()){i64 L=1;for(size_t q=0;q<rows.size();q++){i64 a=llabs(rows[q][piv[q]]);i64 g=std::gcd(a,llabs(rows[q][j]));L=std::lcm(L,a/g);}vector<i64>v(d,0);v[j]=L;for(size_t q=0;q<rows.size();q++)v[piv[q]]=-L*rows[q][j]/rows[q][piv[q]];B.push_back(v);}
  mt19937_64 rg(seed);for(i64 s=1;s<100000;s+=1+s/4)for(int tr=0;tr<60;tr++){vector<i64>x(d,0);i64 l=rg()%(s+1);for(int j=0;j<d;j++)x[j]=l*w[j];for(auto&b:B){i64 a=(i64)(rg()%(2*s+1))-s;for(int j=0;j<d;j++)x[j]+=a*b[j];}
      i64 g=0;bool ok=true;for(i64 v:x){ok&=v>0;g=std::gcd(g,v);}if(!ok)continue;for(auto&v:x)v/=g;for(int i=0;i<d&&ok;i++)for(int j=0;j<i;j++)if(x[i]==x[j])ok=false;if(!ok)continue;
      P q=p;for(int j=0;j<d;j++)q.val[j]=x[j];countonly=true;Out o=analyse(q);countonly=false;if(o.ok&&o.nR==o0.nR&&o.nI==o0.nI&&o.nD==o0.nD)return x;}
  die("no integers");}
int main(int ac,char**av){int r=atoi(av[1]),V=atoi(av[2]),part=atoi(av[3]),parts=atoi(av[4]);double pr=ac>5?atof(av[5]):1;bool all=false;mt19937_64 rg(7+part);
  Gr De=whole(num({{1,1},{3,3},{5,1}},{{3,3},{1,3,5}})),C5[6];C5[0]=De;C5[1]=whole(num({{1,3},{3,3},{5,1}},{{1,1},{3,3},{1,3,5}}));C5[2]=whole(num({{1,1},{2,1},{5,3},{8,1},{12,1}},{{5,5},{1,12},{2,5,8}}));
  C5[3]=whole(num({{1,2},{3,3},{5,1},{7,1}},{{3,3},{1,7},{1,3,5}}));C5[4]=whole(num({{1,2},{3,4},{5,1}},{{1,3},{3,3},{1,3,5}}));C5[5]=whole(num({{1,1},{3,5},{5,1}},{{3,3},{3,3},{1,3,5}}));
  

  long np=0,ok=0,un=0,ix=0;set<string>out;for(int n=r+3;n<=2*r-1;n++){int k0=n-r-2;vector<int>w0;
    function<void(int)>gw=[&](int lo){if((int)w0.size()<n-5){for(int v=lo;v<=V;v++){w0.push_back(v);gw(v);w0.pop_back();}return;}
      for(int c=1;c<=V;c++)for(int x=1;x<c;x++){int e=2*c-x;if(e>V)continue;if(ix++%parts!=part)continue;if(pr<1&&(rg()%1000000)>=pr*1e6)continue;map<int,int>cn;for(int v:w0)cn[v]++;cn[c]+=3;cn[x]++;cn[e]++;
        bool bad=false;for(auto&a:cn)if(a.first==2*c||a.first==3*c||a.first==c+x||a.first==c+e)bad=true;if(bad)continue;P p;p.r=r;p.n=n;p.k=n-r;p.d=cn.size();map<int,int>id;for(auto&a:cn){id[a.first]=p.m.size();p.m.push_back(a.second);p.val.push_back(a.first);}
        set<vector<int>>ys;vector<u64>cur;vector<int>sz;vector<vector<int>>cl;
        function<void(int)>pp=[&](int i){int m=w0.size();if(i==m){if((int)cl.size()!=k0)return;for(auto&q:cl)if(q.size()<2)return;vector<int>y;for(auto&q:cl)y.push_back(accumulate(q.begin(),q.end(),0));sort(y.begin(),y.end());if(!ys.insert(y).second)return;
            p.E.clear();u64 C=1ULL<<(4*id[c]),X=(1ULL<<(4*id[x]))|(1ULL<<(4*id[e]));p.E.push_back(2*C);p.E.push_back(C+X);for(auto&q:cl){u64 g=0;for(int v:q)g+=1ULL<<(4*id[v]);p.E.push_back(g);}sort(p.E.begin(),p.E.end());
            np++;Cap K;cap=&K;Out o=analyse(p);cap=nullptr;if(!o.ok)return;ok++;vector<vector<int>>fb(K.nI);for(size_t q=0;q<K.D.size();q++)fb[K.q[q]].push_back(q);Po po=mk(K.nI,K.AI);bool un1=false;
            for(int t=0;t<K.nI&&!un1;t++)if(K.rk[fb[t][0]]==3&&fb[t].size()>=2&&autos(lower(po,t),De,false)){u64 cc2=0;int cc=-1;for(int q:fb[t]){const F&g=K.D[q];for(u64 h:g){for(int a=0;a<p.d;a++)if(h==3ULL<<(4*a))cc=a;}cc2=0;for(u64 h:g)cc2+=h;}if(cc<0)die("ccc");
              if(K.M.count(cc2-(1ULL<<(4*cc))))continue;bool pb=false;for(int z:po.up[t]){Gr g=lower(po,z);bool h=false;for(int a=1;a<6&&!h;a++)h=autos(g,C5[a],false)>0;if(!h){pb=true;break;}}if(!pb)un1=true;}
            if(!un1)return;un++;Out f=analyse(p);char b[64];snprintf(b,64,"%d|%016llx%016llx",n,f.th[0],f.th[1]);out.insert(b);return;}
          for(size_t q=0;q<cl.size();q++){cl[q].push_back(w0[i]);pp(i+1);cl[q].pop_back();}if((int)cl.size()<k0){cl.push_back({w0[i]});pp(i+1);cl.pop_back();}};
        pp(0);}};
    gw(1);}
  for(auto&q:out)puts(q.c_str());fprintf(stderr,"r=%d V=%d candidates %ld reduced sum-free %ld unprotected %ld types %zu\n",r,V,np,ok,un,out.size());}
