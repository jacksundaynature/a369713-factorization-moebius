// All candidates for the image of the 10-letter pair under a local gluing (see propL.md, Section 4).
// Blocks 0..9 are labelled so that R0* = {012},{4689},{357}. R1*,R2*,R3*: block partitions with sizes (3,4,3),(3,4,3),(3,4,3)
// containing the groups shared with R0; every matching of the entries of y*. Random vector of V*-perp mod p.
#include <vector>
#include <array>
#include <random>
#include <algorithm>
#include <cstdio>
#include <initializer_list>
using namespace std; typedef unsigned long long u; typedef __uint128_t U; const u P=(1ULL<<61)-1;
u mul(u a,u b){U t=(U)a*b;u r=(u)(t&P)+(u)(t>>61);return r>=P?r-P:r;} u sub(u a,u b){return a>=b?a-b:a+P-b;} u add(u a,u b){u r=a+b;return r>=P?r-P:r;}
u pw(u a,u e){u r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
int M(initializer_list<int> l){int m=0;for(int x:l)m|=1<<x;return m;}
typedef array<int,3> R; mt19937_64 rg(7);
bool solve(const vector<array<int,3>>&rs,u*v,const int*id){ // rows: class j of realization k minus class j of R0
  u a[9][10];int m=0;for(size_t k=1;k<rs.size();k++)for(int j=0;j<3;j++){for(int i=0;i<10;i++)a[m][i]=0;for(int i=0;i<10;i++){int d=((rs[k][j]>>i)&1)-((rs[0][j]>>i)&1);a[m][id[i]]=add(a[m][id[i]],d<0?P-1:d);}m++;}
  int piv[10];fill(piv,piv+10,-1);int r=0;
  for(int c=0;c<10&&r<m;c++){int q=r;while(q<m&&!a[q][c])q++;if(q==m)continue;swap_ranges(a[q],a[q]+10,a[r]);u iv=pw(a[r][c],P-2);for(int i=0;i<10;i++)a[r][i]=mul(a[r][i],iv);
    for(int s=0;s<m;s++)if(s!=r&&a[s][c]){u f=a[s][c];for(int i=0;i<10;i++)a[s][i]=sub(a[s][i],mul(f,a[r][i]));}piv[c]=r++;}
  for(int i=0;i<10;i++)if(piv[i]<0)v[i]=rg()%P;
  for(int i=0;i<10;i++)if(piv[i]>=0){u s=0;for(int j=0;j<10;j++)if(piv[j]<0)s=add(s,mul(a[piv[i]][j],v[j]));v[i]=sub(0,s);}
  for(int i=0;i<10;i++)v[i]=v[id[i]];return true;}

// all identifications id of blocks (equal values), injective on the classes of R0*
int id[10];long parts=0,sharedT=0,totT=0,sfT=0,nzT=0;vector<R> L1,L2,L3;R R0;
int O[4][3]={{M({0,1,2}),M({4,6,8,9}),M({3,5,7})},{M({5,7,9}),M({2,4,6,8}),M({0,1,3})},{M({2,3,6}),M({1,7,8,9}),M({0,4,5})},{M({2,3,6}),M({1,4,5,9}),M({0,7,8})}};
int need[4][3][4][3];
int vm(int c){int m=0;for(int i=0;i<10;i++)if(c>>i&1){if(m>>id[i]&1)return -1;m|=1<<id[i];}return m;}
bool comp(int a,int b,int n){int k=__builtin_popcount(a&b);return n>=2?k==n:k<=1;}
struct Q{R b,v;};
void test(){parts++;int pm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  R v0;for(int j=0;j<3;j++)v0[j]=vm(R0[j]);
  vector<Q> l[4];vector<R>*src[4]={0,&L1,&L2,&L3};
  for(int k=1;k<4;k++)for(auto&A:*src[k]){Q q;q.b=A;bool ok=true;for(int j=0;j<3&&ok;j++){q.v[j]=vm(A[j]);if(q.v[j]<0){ok=false;break;}for(int i=0;i<3;i++)ok&=comp(q.v[j],v0[i],need[k][j][0][i]);}if(ok)l[k].push_back(q);}
  for(auto&A:l[1])for(auto&B:l[2]){bool ok=true;for(int j=0;j<3;j++)for(int i=0;i<3;i++)ok&=comp(A.v[j],B.v[i],need[1][j][2][i]);if(!ok)continue;
   for(auto&C:l[3]){ok=true;for(int j=0;j<3&&ok;j++)for(int i=0;i<3;i++)ok&=comp(A.v[j],C.v[i],need[1][j][3][i])&&comp(B.v[j],C.v[i],need[2][j][3][i]);if(!ok)continue;sharedT++;{for(int i=0;i<10;i++)if(id[i]!=i)puts("IDENT");for(int e:R0)printf("%d ",e);for(int e:A.b)printf("%d ",e);for(int e:B.b)printf("%d ",e);for(int e:C.b)printf("%d ",e);puts("");}continue;
    for(auto&p:pm)for(auto&q:pm)for(auto&r:pm){totT++;auto&a=A.b;auto&b=B.b;auto&c=C.b;
      vector<R> rs={R0,{a[p[0]],a[p[1]],a[p[2]]},{b[q[0]],b[q[1]],b[q[2]]},{c[r[0]],c[r[1]],c[r[2]]}};u v[10];solve(rs,v,id);
      bool bad=false;for(int i=0;i<10;i++){bad|=!v[i];for(int j=0;j<i;j++)bad|=(v[i]==v[j])&&(id[i]!=id[j]);}if(bad)continue;nzT++;
      bool ok2=true;for(auto&X:rs)for(int e:X)for(int s=e;s&&ok2;s=(s-1)&e)if(s&(s-1)){u t=0;for(int i=0;i<10;i++)if(s>>i&1)t=add(t,v[i]);for(int i=0;i<10;i++)if(v[i]==t)ok2=false;}
      if(!ok2)continue;sfT++;for(int i=0;i<10;i++)printf("%d ",id[i]);for(auto&X:rs)printf("%d %d %d ",X[0],X[1],X[2]);puts("");}}}
}
void rec(int i){if(i==10){test();return;}
  auto cl=[](int x){return x<3?0:(x==3||x==5||x==7)?2:1;};
  for(int j=0;j<i;j++)if(id[j]==j){bool ok=true;for(int k=j;k<i;k++)if(id[k]==j&&cl(k)==cl(i))ok=false;if(ok){id[i]=j;rec(i+1);}}
  id[i]=i;rec(i+1);}
int main(){R0={O[0][0],O[0][1],O[0][2]};int F=1023;
  for(int k=0;k<4;k++)for(int j=0;j<3;j++)for(int l=0;l<4;l++)for(int i=0;i<3;i++)need[k][j][l][i]=__builtin_popcount(O[k][j]&O[l][i]);
  for(int a=0;a<1024;a++)if(__builtin_popcount(a)==3)for(int b=0;b<1024;b++)if(!(a&b)&&__builtin_popcount(b)==4){int c=F^a^b;
    if((a&M({5,7}))==M({5,7})&&(b&M({4,6,8}))==M({4,6,8})&&(c&M({0,1}))==M({0,1}))L1.push_back({a,b,c});
    if((b&M({8,9}))==M({8,9}))L2.push_back({a,b,c});if((b&M({4,9}))==M({4,9}))L3.push_back({a,b,c});}
  rec(0);fprintf(stderr,"identifications %ld, compatible %ld, with matchings %ld, admissible %ld, sum-free generic %ld\n",parts,sharedT,totT,nzT,sfT);}
