#include <sstream>
#include <fstream>
#define main original_enum_main
#include "enum_audit.cpp"
#undef main

static set<vector<Row>> extensions(Ctx&C,const Space&S,const Fam&A,const Info&I,bool proper){
 set<vector<Row>>out,attempted;
 auto attempt=[&](const Fam&aa,const Fam&bb){
  Fam a,b;set_difference(aa.begin(),aa.end(),bb.begin(),bb.end(),back_inserter(a));set_difference(bb.begin(),bb.end(),aa.begin(),aa.end(),back_inserter(b));
  if(a.size()!=b.size()||a.size()<2)return;
  do{
   Space U=S;bool ok=true;
   for(size_t i=0;i<a.size();i++){Row v{};for(int j=0;j<C.d;j++)v[j]=cnt(a[i],j)-cnt(b[i],j);if(badvec(v,C.d)){ok=false;break;}addrow(U,v);}
   if(!ok||U.rows.size()==S.rows.size()||!attempted.insert(U.rows).second||!lp(U,C.d))continue;
   auto keep=C.val;Info J;bool valid=C.info(U,A,J,false);C.val=keep;
   if(valid)out.insert(U.rows);
  }while(next_permutation(b.begin(),b.end()));
 };
 if(!proper){set<Fam>R(I.R.begin(),I.R.end());for(auto&H:C.parts)if(!R.count(H))attempt(A,H);}
 else{
  map<pair<u64,int>,vector<Fam>>by;
  for(auto&f:I.D){int rk=0;u64 content=0;for(auto g:f){rk+=gsize(g)-1;content+=g;}if(rk>=3&&rk<r_&&f.size()>=2)by[{content,(int)f.size()}].push_back(f);}
  for(auto&item:by){auto&L=item.second;for(size_t i=0;i<L.size();i++)for(size_t j=i+1;j<L.size();j++)if(C.sums(L[i])!=C.sums(L[j]))attempt(L[i],L[j]);}
 }
 return out;
}
static set<Ctx::Key> canonical_extensions(Ctx&C,const Fam&E,const set<vector<Row>>&spaces){
 set<Ctx::Key>keys;
 for(auto&rows:spaces){Space U;U.rows=rows;auto keep=C.val;Info J;if(!C.info(U,E,J,false))die("canonical info");keys.insert(C.canon(U,J));C.val=keep;}
 return keys;
}
int main(){alarm(570);r_=5;n_=9;k_=4;ifstream in("audited-s5-9.txt");string line;int tested=0;
 while(getline(in,line)){
  vector<string>cols;stringstream ss(line);string col;while(getline(ss,col,'|'))cols.push_back(col);
  Ctx C;stringstream mm(cols[0]);int m;while(mm>>m)C.m.push_back(m);C.d=C.m.size();C.sub.d=C.d;
  Space S;stringstream rr(cols[1]);string row;while(getline(rr,row,';')){stringstream rs(row);Row v{};bool any=false;for(int j=0;j<C.d;j++){if(rs>>v[j])any|=v[j]!=0;}if(any)addrow(S,v);}
  Fam E;stringstream ee(cols[2]);u64 g;while(ee>>g)E.push_back(g);
  set<Fam>partset;Fam cur;setparts(C.m,k_,cur,partset,C.d);C.parts.assign(partset.begin(),partset.end());
  Info I;if(!C.info(S,E,I,true))die("state");if(I.R.size()<2)continue;
  auto proper=extensions(C,S,E,I,true);auto first=extensions(C,S,I.R[0],I,false);first.insert(proper.begin(),proper.end());auto fcan=canonical_extensions(C,I.R[0],first);
  for(size_t j=1;j<I.R.size();j++){
   auto next=extensions(C,S,I.R[j],I,false);next.insert(proper.begin(),proper.end());
   auto ncan=canonical_extensions(C,I.R[j],next);if(fcan!=ncan){
    printf("DIFFERENT tested=%d first=%zu next=%zu R=%zu\n",tested,fcan.size(),ncan.size(),I.R.size());
    printf("STATE %s\n",line.c_str());printf("ANCHOR0");for(auto v:I.R[0])printf(" %llu",v);printf("\nANCHOR1");for(auto v:I.R[j])printf(" %llu",v);printf("\n");
    vector<vector<Row>>diff;set_difference(first.begin(),first.end(),next.begin(),next.end(),back_inserter(diff));printf("DIRECTION 0-1 count=%zu\n",diff.size());
    if(diff.empty()){set_difference(next.begin(),next.end(),first.begin(),first.end(),back_inserter(diff));printf("DIRECTION 1-0 count=%zu\n",diff.size());}
    vector<Row> selected;
    auto &from = (diff.empty()? first : next);
    for(auto &rows:next){auto keys=canonical_extensions(C,I.R[j],set<vector<Row>>{rows});if(!fcan.count(*keys.begin())){selected=rows;break;}}
    if(selected.empty())for(auto &rows:first){auto keys=canonical_extensions(C,I.R[0],set<vector<Row>>{rows});if(!ncan.count(*keys.begin())){selected=rows;break;}}
    for(auto&v:selected){for(int c=0;c<C.d;c++)printf("%d ",v[c]);printf("; ");}printf("\n");return 0;
   }
  }
  tested++;if(tested%100==0)fprintf(stderr,"tested %d\n",tested);
 }
 printf("NO DIFFERENCE tested=%d\n",tested);
}
