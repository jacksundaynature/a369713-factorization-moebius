#include <cstdio>
#include <cstdlib>
#include <vector>
using std::vector;

int main(int argc,char**argv){vector<int> lam;for(int i=1;i<argc;i++)lam.push_back(atoi(argv[i]));
 int k=lam.size();vector<long long> base(k);long long M=1;for(int i=0;i<k;i++){base[i]=M;M*=lam[i]+1;}
 vector<unsigned __int128> dp(M,0);dp[0]=1;
 auto dig=[&](long long a,int i){return (int)(a/base[i]%(lam[i]+1));};
 for(long long v=1;v<M;v++){ // unbounded knapsack with vector v: iterate t increasing
   for(long long t=v;t<M;t++){bool ok=true;for(int i=0;i<k;i++) if(dig(t,i)<dig(v,i)){ok=false;break;}
     if(ok) dp[t]+=dp[t-v];}
 }
 unsigned long long r=(unsigned long long)dp[M-1];printf("%llu\n",r);}
