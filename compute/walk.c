/* walk.c: W_a(n), n = 0..N, for the walk model mu(2^a, v^a) = W_a(v-2) (proofs/upper_bounds.md §3-§5).
   States: sorted a-tuples in [0,N]; push DP in order of increasing sum; doubles (ratio estimates).
   Usage: walk a N */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXA 16
static long long C[64][MAXA+2];
static int a, N;
static long long rank_of(const int *q){ long long r=0; for(int t=0;t<a;t++) r+=C[q[t]+t][t+1]; return r; }
int main(int argc,char**argv){
  a=atoi(argv[1]); N=atoi(argv[2]);
  for(int n=0;n<64;n++){C[n][0]=1; for(int k=1;k<=MAXA+1;k++) C[n][k]= n? C[n-1][k-1]+C[n-1][k] : 0;}
  long long S=C[N+a][a];
  double *f=calloc(S,sizeof(double)); int *qs=malloc(sizeof(int)*a*S); int *sum=malloc(sizeof(int)*S);
  /* enumerate tuples, store by rank */
  int q[MAXA]; memset(q,0,sizeof q);
  for(;;){ long long r=rank_of(q); int s=0; for(int t=0;t<a;t++){qs[r*a+t]=q[t]; s+=q[t];} sum[r]=s;
    int t=a-1; while(t>=0 && q[t]==N) t--; if(t<0) break; int v=q[t]+1; for(int u=t;u<a;u++) q[u]=v; }
  /* order by sum (counting sort) */
  int maxs=a*N; long long *cnt=calloc(maxs+2,sizeof(long long)); for(long long r=0;r<S;r++) cnt[sum[r]+1]++;
  for(int s=0;s<=maxs;s++) cnt[s+1]+=cnt[s];
  long long *ord=malloc(sizeof(long long)*S); for(long long r=0;r<S;r++) ord[cnt[sum[r]]++]=r;
  f[0]=1;
  int bi[MAXA],bj[MAXA],js[MAXA],nb; int rr[MAXA];
  for(long long z=0;z<S;z++){ long long r0=ord[z]; double fv=f[r0]; if(fv==0) continue;
    const int *Q=qs+r0*a; nb=0;
    for(int i=0;i<a;){int j=i; while(j<a&&Q[j]==Q[i]) j++; bi[nb]=i; bj[nb]=j; nb++; i=j;}
    memset(js,0,sizeof js);
    for(;;){ int b=0; while(b<nb && js[b]==bj[b]-bi[b]){js[b]=0;b++;} if(b==nb) break; js[b]++;
      for(int t=0;t<a;t++) rr[t]=Q[t];
      for(int c=0;c<nb;c++) for(int t=bj[c]-js[c];t<bj[c];t++) rr[t]++;
      if(rr[a-1]>N) continue;
      int bad=0;
      for(int k=0;k<a&&!bad;k++) for(int l=k+1;l<a;l++){ if(Q[l]>rr[l-1]) break; if(rr[l]>=Q[k]+2){bad=1;break;} }
      if(bad) continue;
      f[rank_of(rr)]-=fv; }
  }
  for(int n=0;n<=N;n++){ int t[MAXA]; for(int u=0;u<a;u++) t[u]=n; double w=f[rank_of(t)];
    double w1= n? f[rank_of((int[MAXA]){0})]:0; (void)w1;
    printf("%d\t%d\t%.17g\n",a,n,w); }
  return 0;
}
