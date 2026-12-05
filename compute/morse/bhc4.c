// Babson–Hersh lexicographic discrete Morse matching on [x,(k)] in the partition-refinement poset (C version of bh.py).
// Labels: (-size of new part, resulting partition lexicographically on descending tuples). For each x != (k):
// enumerate maximal chains by DFS, compute MSIs via "segment is greedy lex-min path in [c_{i-1}, c_{j+1}]",
// truncate, decide criticality, dimension #J-1. Tallies: #crit, Σ(-1)^dim (checked against mu), canonical merge tree
// counts (max m), max #descents of created sizes. Usage: bhc k [x-index-stride offset]  (all x ⊢ k)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXP 64
typedef struct { uint8_t l; uint8_t p[MAXP]; } Part;
static int K;
// ---- interning partitions of K (and only K) ----
static Part *PS; static long NP=0, CAPP=0; static uint64_t HS; static long *ht;
static uint64_t hp(const Part*q){uint64_t h=1469598103934665603ULL;for(int i=0;i<q->l;i++){h^=q->p[i]+1;h*=1099511628211ULL;}return h^q->l;}
static long getid(const Part*q){ uint64_t h=hp(q)&(HS-1); while(ht[h]>=0){ long j=ht[h]; if(PS[j].l==q->l&&!memcmp(PS[j].p,q->p,q->l)) return j; h=(h+1)&(HS-1);} 
  if(NP==CAPP){CAPP=CAPP?2*CAPP:1024;PS=realloc(PS,CAPP*sizeof(Part));} PS[NP]=*q; ht[h]=NP; return NP++; }
static int cmpPart(const Part*a,const Part*b){ int m=a->l<b->l?a->l:b->l; for(int i=0;i<m;i++){ if(a->p[i]!=b->p[i]) return a->p[i]<b->p[i]?-1:1;} return a->l<b->l?-1:(a->l>b->l); }
// covers: per id sorted list of (cover id, new size)
typedef struct { long *c; int *s; int n; int done; } Cov; static Cov *CV; static long CVcap=0;
static void ensureCV(long id){ if(id>=CVcap){ long nc=CVcap?CVcap:1024; while(nc<=id)nc*=2; CV=realloc(CV,nc*sizeof(Cov)); memset(CV+CVcap,0,(nc-CVcap)*sizeof(Cov)); CVcap=nc; } }
static Part tmpP;
static Cov* covers(long id){ ensureCV(id); if(CV[id].done) return &CV[id];
  Part p=PS[id]; long cs[2048]; int ss[2048]; int n=0;
  for(int a=0;a<p.l;a++){ if(a>0&&p.p[a]==p.p[a-1])continue; for(int b=a+1;b<p.l;b++){ if(b>a+1&&p.p[b]==p.p[b-1])continue;
    int s=p.p[a]+p.p[b]; Part q; q.l=p.l-1; int m=0,ins=0; for(int i=0;i<p.l;i++){ if(i==a||i==b)continue; if(!ins&&p.p[i]<s){q.p[m++]=s;ins=1;} q.p[m++]=p.p[i]; } if(!ins)q.p[m++]=s;
    long y=getid(&q); int dup=0; for(int t=0;t<n;t++) if(cs[t]==y){dup=1;break;} if(dup)continue; cs[n]=y; ss[n]=s; n++; } }
  // sort by (-s, partition)
  for(int i=1;i<n;i++){ long c=cs[i]; int s=ss[i]; int j=i-1; while(j>=0 && ( ss[j]<s || (ss[j]==s && cmpPart(&PS[cs[j]],&PS[c])>0))){ cs[j+1]=cs[j]; ss[j+1]=ss[j]; j--; } cs[j+1]=c; ss[j+1]=s; }
  ensureCV(id); CV[id].c=malloc(n*sizeof(long)); CV[id].s=malloc(n*sizeof(int)); memcpy(CV[id].c,cs,n*sizeof(long)); memcpy(CV[id].s,ss,n*sizeof(int)); CV[id].n=n; CV[id].done=1; return &CV[id]; }
// leq(u,v) memo
static uint64_t LS; static uint64_t *lk; static int8_t *lv;
static int binpack(const uint8_t*u,int nu,int i,int*caps,int nv){ if(i==nu){ for(int j=0;j<nv;j++) if(caps[j]) return 0; return 1; }
  int x=u[i]; int seen[MAXP]; int ns=0;
  for(int j=0;j<nv;j++){ int c=caps[j]; if(c<x) continue; int d=0; for(int t=0;t<ns;t++) if(seen[t]==c){d=1;break;} if(d) continue; seen[ns++]=c; caps[j]-=x; if(binpack(u,nu,i+1,caps,nv)){caps[j]+=x;return 1;} caps[j]+=x; } return 0; }
static int leq(long u,long v){ if(u==v) return 1; if(PS[u].l<=PS[v].l) return 0; uint64_t key=((uint64_t)u<<32)|(uint64_t)v; uint64_t h=(key*0x9E3779B97F4A7C15ULL)&(LS-1);
  while(lk[h]!=~0ULL){ if(lk[h]==key) return lv[h]; h=(h+1)&(LS-1);} int caps[MAXP]; for(int j=0;j<PS[v].l;j++)caps[j]=PS[v].p[j]; int r=binpack(PS[u].p,PS[u].l,0,caps,PS[v].l); lk[h]=key; lv[h]=r; return r; }
static long greedy(long u,long v){ Cov*c=covers(u); for(int i=0;i<c->n;i++) if(leq(c->c[i],v)) return c->c[i]; return -1; }
// mu by recursion over up-set (memo)
static long long *MU; static int8_t *MUd; static long MUcap=0;
static long long mu(long x){ if(x>=MUcap){ long nc=MUcap?MUcap:1024; while(nc<=x)nc*=2; MU=realloc(MU,nc*8); MUd=realloc(MUd,nc); memset(MUd+MUcap,0,nc-MUcap); MUcap=nc; }
  if(MUd[x]) return MU[x]; if(PS[x].l==1){MU[x]=1;MUd[x]=1;return 1;}
  // BFS up-set
  long *st=malloc(sizeof(long)*4096*16); long cap=4096*16, sp=0; long *vis=NULL; long nv=0, vcap=0;
  uint64_t VS=1; while(VS<4*(uint64_t)NP+16) VS<<=1; long *vh=malloc(VS*sizeof(long)); memset(vh,-1,VS*sizeof(long));
  st[sp++]=x; long long s=0;
  while(sp){ long q=st[--sp]; Cov*c=covers(q); for(int i=0;i<c->n;i++){ long y=c->c[i]; uint64_t h=((uint64_t)y*0x9E3779B97F4A7C15ULL)&(VS-1); int f=0; while(vh[h]>=0){ if(vh[h]==y){f=1;break;} h=(h+1)&(VS-1);} if(f) continue; vh[h]=y; if(sp==cap){cap*=2; st=realloc(st,cap*sizeof(long));} st[sp++]=y; s+=0; if(nv==vcap){vcap=vcap?2*vcap:1024; vis=realloc(vis,vcap*sizeof(long));} vis[nv++]=y; } }
  long long tot=0; for(long i=0;i<nv;i++) tot+=mu(vis[i]);
  free(st); free(vis); free(vh); MU[x]=-tot; MUd[x]=1; return MU[x]; }
// ---- merge-tree hash-consing ----
static uint64_t TS=1<<22; static uint64_t *tkey; static int *tval; static int ntree=0;
static char **tstr; static long tstrcap=0;
static const char* tS(int id){ static char buf[8][16]; static int r=0; if(id<1000){ r=(r+1)&7; snprintf(buf[r],16,"%d",id); return buf[r]; } return tstr[id-1000]; }
static int tcmp(int a,int b){ return strcmp(tS(a),tS(b)); }
static int treeNode(int a,int b){ if(tcmp(a,b)>0){int t=a;a=b;b=t;} uint64_t key=((uint64_t)(a+1)<<32)|(uint64_t)(b+1); uint64_t h=(key*0x9E3779B97F4A7C15ULL)&(TS-1);
  while(tkey[h]){ if(tkey[h]==key) return tval[h]; h=(h+1)&(TS-1);} tkey[h]=key; tval[h]=1000+ntree; if(ntree>=tstrcap){ tstrcap=tstrcap?2*tstrcap:1024; tstr=realloc(tstr,tstrcap*sizeof(char*)); } { const char*sa=tS(a); size_t la=strlen(sa); const char*sb=tS(b); size_t lb=strlen(sb); char*z=malloc(la+lb+4); z[0]='('; memcpy(z+1,sa,la); z[1+la]=','; memcpy(z+2+la,sb,lb); z[2+la+lb]=')'; z[3+la+lb]=0; tstr[ntree]=z; } ntree++; if((uint64_t)ntree*2>TS){fprintf(stderr,"tree table full\n");exit(1);} return tval[h]; }
// per-x tree counter
static uint64_t CS; static int *ckey; static int *cval;
// ---- DFS ----
static long path[MAXP]; static int sizes[MAXP]; static int depth;
static uint8_t bad[MAXP][MAXP]; // bad[t][e]: c_t != greedy(c_{t-1}, c_e)
static FILE*dumpF=NULL; static long nCrit, nChains; static double xInvR; static double maxInvR=0; static int maxInv=0; static char witness[4096]; static long long signedSum; static int maxDesc; static int maxM;
static void leaf(long x){ int n=depth; nChains++;
  // skipped[i][j] for 1<=i<=j<=n-1: exists t in [i,j] bad[t][j+1]
  static int sk[MAXP][MAXP];
  for(int j=1;j<=n-1;j++){ int any=0; for(int i=j;i>=1;i--){ if(bad[i][j+1]) any=1; sk[i][j]=any; } }
  // MSIs: [i,j] skipped and neither [i+1,j] nor [i,j-1] skipped
  int msa[MAXP*MAXP],msb[MAXP*MAXP],nm=0;
  for(int i=1;i<=n-1;i++) for(int j=i;j<=n-1;j++) if(sk[i][j] && !(i<j && sk[i+1][j]) && !(i<j && sk[i][j-1])) { msa[nm]=i; msb[nm]=j; nm++; }
  int nJ=0; int covered[MAXP]; memset(covered,0,sizeof covered);
  int alive[MAXP*MAXP]; for(int t=0;t<nm;t++) alive[t]=1;
  while(1){ int best=-1; for(int t=0;t<nm;t++) if(alive[t]&&(best<0||msa[t]<msa[best]||(msa[t]==msa[best]&&msb[t]<msb[best]))) best=t; if(best<0) break;
    nJ++; for(int r=msa[best];r<=msb[best];r++) covered[r]=1; int m=msb[best]; alive[best]=0;
    for(int t=0;t<nm;t++) if(alive[t]){ if(msb[t]<=m) alive[t]=0; else if(msa[t]<=m) msa[t]=m+1; }
    for(int t=0;t<nm;t++) if(alive[t]) for(int u=0;u<nm;u++) if(u!=t&&alive[u]&&msa[u]>=msa[t]&&msb[u]<=msb[t]&&!(msa[u]==msa[t]&&msb[u]==msb[t]&&u>t)) { alive[t]=0; break; }
  }
  int crit=1; for(int r=1;r<=n-1;r++) if(!covered[r]){crit=0;break;}
  if(!crit) return;
  nCrit++; signedSum += ((nJ-1)%2==0)?1:-1;
  if(dumpF){ fprintf(dumpF,"C"); for(int t=0;t<=n;t++){ fprintf(dumpF," "); for(int i=0;i<PS[path[t]].l;i++) fprintf(dumpF,"%d%s",PS[path[t]].p[i],i+1<PS[path[t]].l?",":""); } fprintf(dumpF,"\n"); }
  int desc=0; for(int t=2;t<=n;t++) if(sizes[t]<sizes[t-1]) desc++; if(desc>maxDesc) maxDesc=desc;
  { int inv=0; for(int t=1;t<=n;t++) for(int u=t+1;u<=n;u++) if(sizes[t]>sizes[u]) inv++;
    double q=(double)inv/n; if(q>xInvR) xInvR=q; if(q>maxInvR+1e-12){ maxInvR=q; maxInv=inv; int w=0; w+=snprintf(witness+w,4096-w,"x=");
      for(int i=0;i<PS[x].l;i++) w+=snprintf(witness+w,4096-w,"%d%s",PS[x].p[i],i+1<PS[x].l?",":"");
      w+=snprintf(witness+w,4096-w," created sizes:"); for(int t=1;t<=n;t++) w+=snprintf(witness+w,4096-w," %d",sizes[t]);
      w+=snprintf(witness+w,4096-w," inv=%d r=%d",inv,n); } }
  // canonical tree: forest of (value, tree id) — leaves: tree id = value
  int val[MAXP], tid[MAXP], m=PS[x].l; for(int i=0;i<m;i++){ val[i]=PS[x].p[i]; tid[i]=PS[x].p[i]; }
  for(int t=1;t<=n;t++){ int s=sizes[t]; long prev=path[t-1], cur=path[t];
    // find a<=b with a+b=s: removed multiset = prev - cur + {s}
    int cntp[256]={0},cntc[256]={0}; for(int i=0;i<PS[prev].l;i++)cntp[PS[prev].p[i]]++; for(int i=0;i<PS[cur].l;i++)cntc[PS[cur].p[i]]++;
    cntc[s]--; int a=-1,b=-1; for(int v=1;v<256;v++){ int d=cntp[v]-cntc[v]; while(d-->0){ if(a<0)a=v; else b=v; } }
    // pick smallest tree id among parts with value a, then b
    int ia=-1; for(int i=0;i<m;i++) if(val[i]==a&&(ia<0||tcmp(tid[i],tid[ia])<0)) ia=i; int ta=tid[ia]; val[ia]=val[m-1]; tid[ia]=tid[m-1]; m--;
    int ib=-1; for(int i=0;i<m;i++) if(val[i]==b&&(ib<0||tcmp(tid[i],tid[ib])<0)) ib=i; int tb=tid[ib]; val[ib]=val[m-1]; tid[ib]=tid[m-1]; m--;
    val[m]=s; tid[m]=treeNode(ta,tb); m++; }
  int T=tid[0]; uint64_t h=((uint64_t)T*0x9E3779B97F4A7C15ULL)&(CS-1); while(ckey[h]&&ckey[h]!=T) h=(h+1)&(CS-1); if(!ckey[h]){ckey[h]=T;cval[h]=0;} cval[h]++; if(cval[h]>maxM) maxM=cval[h];
}
static void dfs(long x){ long cur=path[depth]; if(PS[cur].l==1){ leaf(x); return; }
  Cov*c=covers(cur); int n=c->n; long cs[2048]; int ss[2048]; memcpy(cs,c->c,n*sizeof(long)); memcpy(ss,c->s,n*sizeof(int));
  for(int i=0;i<n;i++){ long y=cs[i]; depth++; path[depth]=y; sizes[depth]=ss[i];
    // bad[t][depth] for t=1..depth-1: c_t != greedy(c_{t-1}, y)
    for(int t=1;t<depth;t++) bad[t][depth]=(greedy(path[t-1],y)!=path[t]);
    dfs(x); depth--; } }
static uint8_t gp[MAXP]; static long *xs; static long nx=0;
static void genall(int rem,int mx,int l){ if(!rem){ Part q; q.l=l; memcpy(q.p,gp,l); long id=getid(&q); xs=realloc(xs,(nx+1)*sizeof(long)); xs[nx++]=id; return; } for(int c=(mx<rem?mx:rem);c>=1;c--){ gp[l]=c; genall(rem-c,c,l+1);} }
int main(int argc,char**argv){ K=atoi(argv[1]); int stride=argc>2?atoi(argv[2]):1, off=argc>3?atoi(argv[3]):0; int onesF=argc>4?atoi(argv[4]):-1;
  HS=1<<22; ht=malloc(HS*sizeof(long)); memset(ht,-1,HS*sizeof(long)); LS=1ULL<<26; lk=malloc(LS*8); memset(lk,0xff,LS*8); lv=malloc(LS);
  tkey=calloc(TS,8); tval=calloc(TS,4); CS=1<<20; ckey=calloc(CS,4); cval=calloc(CS,4);
  genall(K,K,0);
  if(getenv("DUMP")) dumpF=fopen(getenv("DUMP"),"w");
  if(argc>5){ Part q; q.l=0; char*s2=strdup(argv[5]); for(char*tok=strtok(s2,",");tok;tok=strtok(NULL,",")) q.p[q.l++]=atoi(tok); long id=getid(&q); xs[0]=id; nx=1; off=0; stride=1; onesF=-1; }
  long totCrit=0, totChains=0; long long totAbsMu=0; int bad=0; int gMaxM=0, gMaxDesc=0; long argM=-1,argD=-1;
  for(long ix=off; ix<nx; ix+=stride){ long x=xs[ix]; if(PS[x].l==1) continue; if(onesF>=0){ int o=0; for(int i=0;i<PS[x].l;i++) if(PS[x].p[i]==1) o++; if(o!=onesF) continue; }
    nCrit=0; nChains=0; signedSum=0; maxDesc=0; maxM=0; xInvR=0; memset(ckey,0,CS*4);
    depth=0; path[0]=x; dfs(x);
    long long m=mu(x); totAbsMu+= m<0?-m:m; totCrit+=nCrit; totChains+=nChains;
    if(signedSum!=m){ bad++; fprintf(stderr,"MISMATCH x="); for(int i=0;i<PS[x].l;i++)fprintf(stderr,"%d,",PS[x].p[i]); fprintf(stderr," signed=%lld mu=%lld\n",signedSum,m); }
    if(maxM>gMaxM){gMaxM=maxM;argM=x;} if(maxDesc>gMaxDesc){gMaxDesc=maxDesc;argD=x;}
    printf("x "); for(int i=0;i<PS[x].l;i++)printf("%d%s",PS[x].p[i],i+1<PS[x].l?",":""); printf(" crit %ld mu %lld maxm %d maxdesc %d chains %ld invr %.4f\n",nCrit,m,maxM,maxDesc,nChains,xInvR); fflush(stdout);
  }
  printf("TOTAL k=%d Scrit=%ld S=%lld chains=%ld maxm=%d maxdesc=%d mismatches=%d maxinv/r=%.4f witness: %s\n",K,totCrit,totAbsMu,totChains,gMaxM,gMaxDesc,bad,maxInvR,witness);
  if(dumpF) fclose(dumpF); return 0; }
