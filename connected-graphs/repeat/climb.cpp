// refclimb target_n [DEL]  < parents(g6, KK vertices) > children g6. ALL 2^K neighbourhoods, no twin reduction.
// last level: prints every child whose certified LE lower bound is < 2tau+DEL+EPS (EPS=1e-5)
#include "core.h"
#ifndef KK
#define KK 11
#endif
int main(int c,char**v){const int K=KK,M=KK+1;int n=atoi(v[1]);double DEL=c>2?atof(v[2]):0;char b[64],o[64];long np=0,ch=0,out=0;
 auto pr=[&](const Gr&g){wr6(g.N,M,o);puts(o);out++;};LabQ<M,decltype(pr)> Q(n,DEL,pr);
 struct{D a[M][M];}F;Gr q[8];int nq=0;double T[8];
 auto fin=[&]{if(!nq)return;for(int l=nq;l<8;l++)put<M>(F,q[0],l);D r=LElow<M>(F.a,14);bool any=false;for(int l=0;l<nq;l++)any|=!(r[l]>=T[l]);
   if(any){r=vmax(r,LElow<M>(F.a,45));for(int l=0;l<nq;l++)if(!(r[l]>=T[l]))pr(q[l]);}nq=0;};
 static unsigned char al[1<<K];
 while(fgets(b,64,stdin)){Gr p;memset(&p,0,sizeof p);if(rd6(b,p.N)!=K){fprintf(stderr,"bad line\n");return 1;}np++;
  al[0]=0;for(u32 S=1;S<(1u<<K);S++){int x=31-__builtin_clz(S);u32 R=S^(1u<<x);al[S]=std::max<int>(al[R],1+al[R&~p.N[x]]);}
  for(u32 N=0;N<(1u<<K);N++){Gr g=p;g.N[K]=N;for(int i=0;i<K;i++)if(N>>i&1)g.N[i]|=1u<<K;g.al=std::max<int>(al[(1u<<K)-1],1+al[((1u<<K)-1)&~N]);ch++;
   if(M<n)Q.add(g);else{q[nq]=g;put<M>(F,g,nq);T[nq]=2.0*(M-g.al)+DEL+1e-5;if(++nq==8)fin();}}}
 Q.flush();fin();fprintf(stderr,"n=%d %d->%d parents %ld children %ld s1 %ld out %ld\n",n,K,M,np,ch,Q.s1,out);}
