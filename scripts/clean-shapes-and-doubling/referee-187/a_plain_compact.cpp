#include <algorithm>
#include <unistd.h>
#include <sys/resource.h>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Term=pair<int,int>;
struct Engine {
 int N,D; vector<vector<int>> nexts; vector<vector<long long>> count;
 vector<vector<vector<long long>>> prefix;
 Engine(string file){
  ifstream f(file);f>>N>>D;nexts.resize(N+1);
  for(int i=0;i<N;i++){int cnt;f>>cnt;for(int j=0;j<cnt;j++){int x;f>>x;nexts[i+1].push_back(x);}}
  for(int i=0;i<N;i++)nexts[0].push_back(i);
  count.assign(D+1,vector<long long>(N+1,1));
  prefix.assign(D+1,vector<vector<long long>>(N+1,vector<long long>(N+1)));
  for(int k=1;k<=D;k++)for(int p=0;p<=N;p++){
    long long s=0;int j=0;
    for(int x=0;x<N;x++){
      prefix[k][p][x]=s;
      if(j<(int)nexts[p].size()&&nexts[p][j]==x){s+=count[k-1][x+1];j++;}
    }
    prefix[k][p][N]=s;count[k][p]=s;
  }
 }
 int face_rank(const vector<int>&s,int omit){
  long long rank=0;int p=0,k=(int)s.size()-1;
  for(int i=0;i<(int)s.size();i++)if(i!=omit){rank+=prefix[k][p][s[i]];p=s[i]+1;k--;}
  assert(rank<2147483647LL);return (int)rank;
 }
 void enumerate(int k,int p,vector<int>&s,vector<vector<Term>>&cols,vector<vector<int>>&rows){
  if(k==0){
   int id=cols.size();vector<Term> col;col.reserve(s.size());
   for(int i=0;i<(int)s.size();i++)col.emplace_back(face_rank(s,i),(i%2)?-1:1);
   sort(col.begin(),col.end());
   for(auto [r,v]:col)rows[r].push_back(id);
   cols.push_back(move(col));return;
  }
  for(int x:nexts[p])if(count[k-1][x+1]){s.push_back(x);enumerate(k-1,x+1,s,cols,rows);s.pop_back();}
 }
 void matrix(int k,string key){
  int nr=count[k-1][0],nc=count[k][0];
  vector<vector<Term>> cols;cols.reserve(nc);vector<vector<int>> rows(nr);vector<int> face;
  enumerate(k,0,face,cols,rows);assert(cols.size()==nc);
  vector<int> live(nr);for(int i=0;i<nr;i++)live[i]=rows[i].size();
  deque<int> queue;vector<unsigned char> queued(nc,1);for(int j=0;j<nc;j++)queue.push_back(j);
  long long units=0;
  while(!queue.empty()){
   int j=queue.front();queue.pop_front();queued[j]=0;auto &col=cols[j];
   int r=-1,p=0;
   for(auto [s,v]:col)if((v==1||v==-1)&&(r==-1||live[s]<live[r])){r=s;p=v;}
   if(r==-1)continue;
   vector<int> affected=move(rows[r]);sort(affected.begin(),affected.end());affected.erase(unique(affected.begin(),affected.end()),affected.end());
   for(int h:affected){
    if(h==j)continue;auto &other=cols[h];auto it=lower_bound(other.begin(),other.end(),Term{r,numeric_limits<int>::min()});
    if(it==other.end()||it->first!=r)continue;
    int q=it->second*p;vector<Term> result;result.reserve(other.size()+col.size());size_t a=0,b=0;
    while(a<other.size()||b<col.size()){
     if(b==col.size()||(a<other.size()&&other[a].first<col[b].first)){result.push_back(other[a++]);continue;}
     int s=col[b].first;long long nv=-(long long)q*col[b].second;bool had=a<other.size()&&other[a].first==s;
     if(had)nv+=other[a++].second;
     assert(nv>=numeric_limits<int>::min()&&nv<=numeric_limits<int>::max());
     if(nv){result.emplace_back(s,(int)nv);if(!had){rows[s].push_back(h);live[s]++;}}
     else if(had)live[s]--;
     b++;
    }
    other.swap(result);if(!other.empty()&&!queued[h]){queue.push_back(h);queued[h]=1;}
   }
   for(auto [s,v]:col)live[s]--;
   vector<Term>().swap(col);units++;
   assert(live[r]==0);vector<int>().swap(rows[r]);
  }
  ofstream out("a_compact_"+key+"_"+to_string(k-1)+".json");
  out<<"{\"degree\":"<<k-1<<",\"rows\":"<<nr<<",\"cols\":"<<nc<<",\"unit_pivots\":"<<units<<",\"residual\":[";bool first=true;
  for(int j=0;j<nc;j++)if(!cols[j].empty()){
   if(!first)out<<",";first=false;out<<"[";bool ff=true;
   for(auto [r,v]:cols[j]){if(!ff)out<<",";ff=false;out<<"["<<r<<","<<v<<"]";}out<<"]";
  }out<<"]}\n";
  cout<<key<<" degree "<<k-1<<" matrix "<<nr<<" x "<<nc<<" units "<<units<<endl;
 }
};
int main(int argc,char**argv){
 alarm(840);
 assert(argc>=2);string key=argv[1];Engine e("a_core_"+key+".txt");
 if(argc>2)e.matrix(stoi(argv[2])+1,key);
 else for(int k=1;k<=e.D;k++)e.matrix(k,key);
 struct rusage u;getrusage(RUSAGE_SELF,&u);cout<<"MAXRSS "<<u.ru_maxrss<<endl;
}
