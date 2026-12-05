// A(x) = number of saturated chains x -> (k) in P_k (coarsening by merges) such that every interior element is
// skippable: (y_{i-1}, y_i, y_{i+1}) is not the lexicographically first chain of the rank-2 interval
// [y_{i-1}, y_{i+1}]. Labels of a cover u->v: (-(new part size), v as sorted-descending tuple, ascending lex).
// DP over covers: N(y->z) = [z=top] + sum_{z->w, skippable(y,z,w)} N(z->w); A(x) = sum_{x->z} N(x->z).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef __int128 i128;
#ifndef SGN
#define SGN 1
#endif
int K; int P=0, cap=0;
unsigned char **part; unsigned char *len;
// hash map from partition (as bytes) to index
#define HS (1<<22)
int *htab;
unsigned long long hsh(const unsigned char*p,int l){ unsigned long long h=1469598103934665603ULL; for(int i=0;i<l;i++){ h^=p[i]; h*=1099511628211ULL;} h^=l; return h; }
int find(const unsigned char*p,int l){ unsigned long long h=hsh(p,l)&(HS-1); while(htab[h]>=0){ int i=htab[h]; if(len[i]==l && !memcmp(part[i],p,l)) return i; h=(h+1)&(HS-1);} return -1; }
void insert(const unsigned char*p,int l){ if(P==cap){cap=cap?cap*2:1024; part=realloc(part,cap*sizeof*part); len=realloc(len,cap);} part[P]=malloc(l); memcpy(part[P],p,l); len[P]=l; unsigned long long h=hsh(p,l)&(HS-1); while(htab[h]>=0) h=(h+1)&(HS-1); htab[h]=P; P++; }
unsigned char buf[256];
void gen(int rem,int maxp,int l){ if(rem==0){ insert(buf,l); return; } for(int x=(rem<maxp?rem:maxp);x>=1;x--){ buf[l]=x; gen(rem-x,x,l+1);} }
int **cov; int *ncov; int *newsz_dummy;
int cmpint(const void*a,const void*b){ return *(int*)a-*(int*)b; }
int labcmp_y; // unused
typedef struct { int newsz; int idx; } C;
int ccmp(const void*a,const void*b){ const C*x=a,*y=b; if(x->newsz!=y->newsz) return SGN*(y->newsz - x->newsz);
  int l=len[x->idx]; int c=memcmp(part[x->idx],part[y->idx],l); return c; }
int **covsorted; // by index, for membership
int member(int v,int w){ // is w a cover of v?
  int lo=0,hi=ncov[v]-1; int *a=covsorted[v]; while(lo<=hi){ int m=(lo+hi)/2; if(a[m]==w) return 1; if(a[m]<w) lo=m+1; else hi=m-1;} return 0; }
int main(int argc,char**argv){
  K=atoi(argv[1]); htab=malloc(sizeof(int)*HS); memset(htab,-1,sizeof(int)*HS);
  gen(K,K,0);
  cov=malloc(sizeof(int*)*P); covsorted=malloc(sizeof(int*)*P); ncov=calloc(P,sizeof(int));
  for(int u=0;u<P;u++){
    int l=len[u]; C tmp[2000]; int n=0;
    for(int a=0;a<l;a++){ if(a>0 && part[u][a]==part[u][a-1]) continue;
      for(int b=a+1;b<l;b++){ if(b>a+1 && part[u][b]==part[u][b-1]) continue;
        int s=part[u][a]+part[u][b]; unsigned char q[256]; int m=0; int ins=0;
        for(int c=0;c<l;c++){ if(c==a||c==b) continue; if(!ins && s>=part[u][c]){ q[m++]=s; ins=1;} q[m++]=part[u][c]; }
        if(!ins) q[m++]=s;
        int v=find(q,m); int dup=0; for(int t=0;t<n;t++) if(tmp[t].idx==v) dup=1; if(!dup){ tmp[n].newsz=s; tmp[n].idx=v; n++; } } }
    qsort(tmp,n,sizeof(C),ccmp);
    cov[u]=malloc(sizeof(int)*(n?n:1)); covsorted[u]=malloc(sizeof(int)*(n?n:1)); ncov[u]=n;
    for(int t=0;t<n;t++){ cov[u][t]=tmp[t].idx; covsorted[u][t]=tmp[t].idx; }
    qsort(covsorted[u],n,sizeof(int),cmpint);
  }
  // order partitions by number of parts ascending (top first)
  int *ord=malloc(sizeof(int)*P); int c=0; for(int l=1;l<=K;l++) for(int u=0;u<P;u++) if(len[u]==l) ord[c++]=u;
  int top=-1; for(int u=0;u<P;u++) if(len[u]==1) top=u;
  // N for edge (y, j) stored at off[y]+j
  long *off=malloc(sizeof(long)*(P+1)); off[0]=0; for(int u=0;u<P;u++) off[u+1]=off[u]+ncov[u];
  i128 *N=calloc(off[P],sizeof(i128));
  i128 tot=0, totf=0, mx=0, mxf=0; int amx=-1, amxf=-1;
  for(int oi=0;oi<P;oi++){ int y=ord[oi];
    for(int j=0;j<ncov[y];j++){ int z=cov[y][j]; i128 v=0;
      if(z==top) v=1;
      else for(int t=0;t<ncov[z];t++){ int w=cov[z][t];
        // skippable(y,z,w): some earlier cover v' of y (before z in label order) with w covering v'
        int skip=0; for(int q=0;q<j;q++){ if(member(cov[y][q],w)){ skip=1; break; } }
        if(skip) v+=N[off[z]+t]; }
      N[off[y]+j]=v; }
    if(len[y]>=2){ i128 A=0; for(int j=0;j<ncov[y];j++) A+=N[off[y]+j];
      tot+=A; if(A>mx){mx=A; amx=y;} int onesfree=(part[y][len[y]-1]>=2);
      if(onesfree){ totf+=A; if(A>mxf){mxf=A; amxf=y;} }
      if(argc>2){ for(int i=0;i<len[y];i++) printf("%d%s",part[y][i],i+1<len[y]?",":""); printf(" %.0f\n",(double)A); } }
  }
  printf("k %d  sumA %.6e  maxA %.6e  sumA_onesfree %.6e  maxA_onesfree %.6e  argmax ",K,(double)tot,(double)mx,(double)totf,(double)mxf);
  for(int i=0;i<len[amx];i++) printf("%d.",part[amx][i]); printf("  argmaxf "); if(amxf>=0) for(int i=0;i<len[amxf];i++) printf("%d.",part[amxf][i]); printf("\n");
  return 0;
}
