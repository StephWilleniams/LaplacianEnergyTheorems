// climb n < parents(g6, K vertices) > children(g6): K = compile-time parent size. If K+1<n: labelled test at level K+1. If K+1==n: LE-2tau directly, prints those < EPS.
#include "lab.h"
#include "eigd.h"
#ifndef KK
#define KK 11
#endif
static double DEL=0; const int K=KK,M=KK+1; 
static bool conn(const u32*a,int n){u32 s=1,f=1;while(f){int x=__builtin_ctz(f);f&=f-1;u32 y=a[x]&~s;s|=y;f|=y;}return s==(1u<<n)-1;}
int main(int c,char**v){_mm_setcsr(_mm_getcsr()|0x8040);int n=atoi(v[1]);double EPS=c>2?atof(v[2]):1e-6;const bool fin=M==n; DEL=getenv("DEL")?atof(getenv("DEL")):0;int j=n-M,Y=j*(j-1)/2;static LAB<M> F,G;G.warm=true;long tot=0,ch=0,s1=0,s2=0;
 static u32 qa[LN][32],pa[LN][32];double T[LN],TP[LN];int nq=0,np=0;double mc=1e9;string mg;
 for(auto B:{&F,&G})for(int i=0;i<M;i++)for(int l=0;l<LN;l++){B->lo[i][l]=0;B->hi[i][l]=j;}
 auto load=[&](auto&B,u32 w[LN][32],int m){for(int l=0;l<LN;l++){u32*g=w[l<m?l:0];for(int b=1;b<M;b++)for(int i=0;i<b;i++)B.a[i][b][l]=(float)(g[b]>>i&1);}};
 auto flp=[&]{if(!np)return;load(G,pa,np);G.run(n,Y,10,.6,.25,14,.3,.1);for(int l=0;l<np;l++)if(!(G.lb[l]>=TP[l])){s2++;puts(g6(pa[l],M).c_str());}np=0;};
 auto fl=[&]{if(!nq)return;load(F,qa,nq);
  if(fin){V A[M][M],Q[M][M];alignas(64) float t[LN],mu[M][LN];for(int i=0;i<M;i++){for(int l=0;l<LN;l++)t[l]=__builtin_popcount(qa[l<nq?l:0][i]);A[i][i]=_mm512_load_ps(t);for(int b=i+1;b<M;b++)A[i][b]=_mm512_sub_ps(_mm512_setzero_ps(),_mm512_load_ps(F.a[i][b]));}
   jac<M,false>(A,Q,6);for(int i=0;i<M;i++)_mm512_store_ps(mu[i],A[i][i]);
   for(int l=0;l<nq;l++){double s=0,d=0;for(int i=0;i<M;i++)d+=__builtin_popcount(qa[l][i]);d/=M;for(int i=0;i<M;i++)s+=fabs(mu[i][l]-d);
    if(s<T[l]+EPS+1e-3){double e=LEd(qa[l],M)-T[l];bool co=conn(qa[l],M);if(co&&e<mc-1e-9){mc=e;mg=g6(qa[l],M);}if(e<EPS){s2++;printf("%s %.9f %d\n",g6(qa[l],M).c_str(),e,co);}}}}
  else{F.run(n,Y,5,1.0,.35);for(int l=0;l<nq;l++)if(!(F.lb[l]>=T[l])){s1++;memcpy(pa[np],qa[l],128);TP[np]=T[l];for(int i=0;i<M;i++)G.e[i][np]=F.e[i][l];G.y[np]=F.y[l];if(++np==LN)flp();}}
  nq=0;};
 char b[64];while(fgets(b,64,stdin)){u32 a[32]={0};parse6(b,a);tot++;
  int tw[32];for(int i=0;i<K;i++){tw[i]=-1;for(int h=i-1;h>=0;h--)if((a[i]&~(1u<<h))==(a[h]&~(1u<<i))){tw[i]=h;break;}}
  for(u32 N=0;N<(1u<<K);N++){bool ok=true;for(u32 t=N;t&&ok;t&=t-1){int i=__builtin_ctz(t);if(tw[i]>=0&&!(N>>tw[i]&1))ok=false;}if(!ok)continue;ch++;
   u32*g=qa[nq];memset(g,0,128);memcpy(g,a,4*K);g[K]=N;for(u32 t=N;t;t&=t-1)g[__builtin_ctz(t)]|=1u<<K;int al=alphaR(g,(1u<<M)-1);
   T[nq]=fin?2.0*(M-al):2.0*M*(1-al/(double)n)+DEL*M/n+.01;if(++nq==LN)fl();}}
 fl();flp();fprintf(stderr,"n=%d level %d->%d parents %ld children %ld s1 %ld out %ld mincon %.9f %s\n",n,K,M,tot,ch,s1,s2,mc,mg.c_str());}
