// Elements of type Delta in given types: marks R [all] < "type|hI|name|state line"; one line per element on stdout (columns: README.md), counts on stderr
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
int main(int ac,char**av){int r=atoi(av[1]);bool all=ac>2&&string(av[2])=="all";
  Gr De=whole(num({{1,1},{3,3},{5,1}},{{3,3},{1,3,5}})),C[6];C[0]=De;C[1]=whole(num({{1,3},{3,3},{5,1}},{{1,1},{3,3},{1,3,5}}));C[2]=whole(num({{1,1},{2,1},{5,3},{8,1},{12,1}},{{5,5},{1,12},{2,5,8}}));
  C[3]=whole(num({{1,2},{3,3},{5,1},{7,1}},{{3,3},{1,7},{1,3,5}}));C[4]=whole(num({{1,2},{3,4},{5,1}},{{1,3},{3,3},{1,3,5}}));C[5]=whole(num({{1,1},{3,5},{5,1}},{{3,3},{3,3},{1,3,5}}));
  if(all){for(int i=0;i<6;i++)fprintf(stderr,"C%d N=%d covers=%zu aut=%ld\n",i,C[i].N,C[i].A.size(),autos(C[i],C[i],true));}
  string ln;long nt=0,nd=0,ne=0,maxn=0;while(getline(cin,ln)){nt++;size_t a=ln.find('|'),b=ln.find('|',a+1),c=ln.find('|',b+1);string th=ln.substr(0,a),hI=ln.substr(a+1,b-a-1),ref=ln.substr(b+1,c-b-1);auto f=splitb(ln.substr(c+1));int nR;P p=loadP(f,r,nR);
    Cap K;cap=&K;Out o=analyse(p);cap=nullptr;if(!o.ok||o.nR!=nR)die("state");
    vector<vector<int>>fb(K.nI);for(size_t i=0;i<K.D.size();i++)fb[K.q[i]].push_back(i);
    auto isR=[&](int t){return K.rk[fb[t][0]]==3;};Po po;bool have=false;vector<i64>x;int idx=0;vector<int>T;
    for(int t=0;t<K.nI;t++)if(isR(t)&&(all||fb[t].size()>=2)){if(!have){po=mk(K.nI,K.AI);have=true;}if(autos(lower(po,t),De,false))T.push_back(t);}
    if(T.empty())continue;nd++;x=integers(p,f,o,strtoull(th.substr(16).c_str(),0,16));AutS S(po);
    string head=th+"\t"+hI+"\t"+ref+"\t"+to_string(p.n)+"\t"+to_string(p.d)+"\t"+to_string(o.nI)+"\t"+to_string(o.nD)+"\t"+to_string(nR)+"\t"+mul(p.Wc(),x)+"\t";{vector<i64>y;for(u64 g:p.E){i64 s=0;for(int c=0;c<p.d;c++)s+=x[c]*ct(g,c);y.push_back(s);}sort(y.begin(),y.end());for(size_t i=0;i<y.size();i++)head+=(i?",":"")+to_string(y[i]);}
    for(int t:T){ne++;idx++; // the two families {xe,ccc}, {cc,cxe}
      int cc=-1;u64 xe=0,co=0;if(fb[t].size()!=2)die("Delta: fibre");for(int i:fb[t]){const F&g=K.D[i];if(g.size()!=2)die("Delta: family");for(int s=0;s<2;s++)for(int c=0;c<p.d;c++)if(g[s]==3ULL<<(4*c)){cc=c;xe=g[1-s];co=g[0]+g[1];}}
      if(cc<0||gs(xe)!=2||ct(xe,cc))die("Delta: ccc");vector<int>e;for(int c=0;c<p.d;c++)for(int s=0;s<ct(xe,c);s++)e.push_back(c);if(e[0]==e[1])die("Delta: x=e");F g2{2ULL<<(4*cc),(1ULL<<(4*cc))+xe};sort(g2.begin(),g2.end());bool f2=false;for(int i:fb[t])f2|=K.D[i]==g2;if(!f2||2*x[cc]!=x[e[0]]+x[e[1]])die("Delta: cc,cxe");
      if(x[e[0]]>x[e[1]])swap(e[0],e[1]);u64 W0=p.Wc()-co;bool pa=K.M.count((2ULL<<(4*cc))+xe);
      string cs;bool pb=false;vector<int>ty;for(int z:po.up[t]){Gr g=lower(po,z);int k=0;for(int i=1;i<6&&!k;i++)if(autos(g,C[i],false))k=i;ty.push_back(k);if(!k)pb=true;}sort(ty.begin(),ty.end());for(int k:ty)cs+=(cs.empty()?"":",")+(k?"C"+to_string(k):string("-"));
      int m=-1;vector<int>at;Po&q=po;{vector<char>se(K.nI,0);vector<int>st{t};se[t]=1;for(size_t i=0;i<st.size();i++)for(int w:q.dn[st[i]])if(!se[w]){se[w]=1;st.push_back(w);}for(int v:st)if(K.rk[fb[v][0]]==1)at.push_back(v);}
      auto nm=[&](int v){return K.D[fb[v][0]][0];};for(int v:at)if(nm(v)==xe)m=v;if(m<0||at.size()!=4)die("Delta: atoms");string orb;int os=0;for(int v:at)if(v==m||S.find(t,m,v)){os++;if(v!=m)orb+=(orb.empty()?"":";")+mul(nm(v),x);}
      maxn=max(maxn,S.nodes);printf("%s\t%d\t%lld\t%lld\t%lld\t%s\t%d\t%d\t%s\t%d\t%s\n",head.c_str(),idx,(long long)x[cc],(long long)x[e[0]],(long long)x[e[1]],W0?mul(W0,x).c_str():"-",pa,pb,cs.c_str(),os,orb.empty()?"-":orb.c_str());}}
  fprintf(stderr,"types %ld with Delta %ld elements %ld max_search_nodes %ld\n",nt,nd,ne,maxn);}
