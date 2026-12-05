// X~(nu,(k)) = sum_{z in (nu,(k)], z==(k) or z admits a single merge of nu} mu(z,(k)), from a mu dump "parts mu" per line.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { int np; int p[40]; int s; long long mu; } E;
E e[400000]; int M=0, K;
static int bins[40];
static int pack(const int*u,int nu,int i,int nb){
  if(i==nu) return 1;
  for(int j=0;j<nb;j++){ if(bins[j]>=u[i]){ int dup=0; for(int t=0;t<j;t++) if(bins[t]==bins[j]){dup=1;break;} if(dup) continue;
    bins[j]-=u[i]; if(pack(u,nu,i+1,nb)){bins[j]+=u[i]; return 1;} bins[j]+=u[i]; } }
  return 0;
}
int le(const int*u,int nu,int su,const E*w){ if(su>w->s) return 0; if(nu==0) return 1; if(nu>0 && u[0]>w->p[0]) return 0; for(int j=0;j<w->np;j++) bins[j]=w->p[j]; return pack(u,nu,0,w->np); }
int cmpd(const void*a,const void*b){ return *(int*)b-*(int*)a; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char line[1000];
  while(fgets(line,sizeof line,f)){
    char*sp=strchr(line,' '); if(!sp) continue; *sp=0; E x; memset(&x,0,sizeof x); x.mu=atoll(sp+1);
    char*t=strtok(line,","); while(t){ int v=atoi(t); if(v>=2){ x.p[x.np++]=v; x.s+=v;} t=strtok(0,","); }
    e[M++]=x;
  }
  K=0; for(int i=0;i<M;i++) if(e[i].np==1 && e[i].s>K) K=e[i].s;
  long long best=0; int bi=-1; long long bestmu=0;
  for(int i=0;i<M;i++){
    E*nu=&e[i]; if(nu->np<2 || nu->s>K-2) continue;
    // merges
    int nm=0; int mg[400][40]; int ml[400];
    for(int a=0;a<nu->np;a++) for(int b=a+1;b<nu->np;b++){
      int q=0; for(int c=0;c<nu->np;c++) if(c!=a&&c!=b) mg[nm][q++]=nu->p[c]; mg[nm][q++]=nu->p[a]+nu->p[b];
      qsort(mg[nm],q,sizeof(int),cmpd); ml[nm]=q;
      int dup=0; for(int t=0;t<nm;t++) if(ml[t]==q && !memcmp(mg[t],mg[nm],q*sizeof(int))) {dup=1;break;}
      if(!dup) nm++;
    }
    long long X=0;
    for(int j=0;j<M;j++){ E*z=&e[j]; if(j==i) continue; if(!le(nu->p,nu->np,nu->s,z)) continue;
      int top=(z->np==1 && z->s==K); int nmf=0;
      if(!top) for(int t=0;t<nm;t++){ int sm=0; for(int c=0;c<ml[t];c++) sm+=mg[t][c]; if(le(mg[t],ml[t],sm,z)){nmf=1;break;} }
      if(top||nmf) X+=z->mu;
    }
    if(llabs(X)>best){best=llabs(X); bi=i; bestmu=nu->mu;}
    if(argc>2){ for(int c=0;c<nu->np;c++) printf("%d%s",nu->p[c],c+1<nu->np?",":""); printf(" %lld %lld\n",X,nu->mu); }
  }
  fprintf(stderr,"K=%d max|Xt|=%lld at ",K,best); for(int c=0;c<e[bi].np;c++) fprintf(stderr,"%d,",e[bi].p[c]); fprintf(stderr," (its mu %lld)\n",bestmu);
}
