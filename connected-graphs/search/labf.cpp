// usage: labf n in.bin out.bin [sample stride]  : labelled filter at level 11 for target n
#include "lab.h"
typedef unsigned long long ull; const int K=11;
int main(int c,char**v){int n=atoi(v[1]);FILE*f=fopen(v[2],"rb"),*o=fopen(v[3],"wb");int st=c>4?atoi(v[4]):1;int j=n-K,Y=j*(j-1)/2;static LAB<K> F,G;G.warm=true;
 ull x;ull q[LN],p[LN];double T[LN],TP[LN];int nq=0,np=0;long tot=0,s1=0,s2=0,idx=0;
 auto ini=[&](auto&B){for(int i=0;i<K;i++)for(int l=0;l<LN;l++){B.lo[i][l]=0;B.hi[i][l]=j;}};ini(F);ini(G);
 auto load=[&](auto&B,ull*w,int m){for(int l=0;l<LN;l++){ull g=w[l<m?l:0];for(int b=1;b<K;b++)for(int i=0;i<b;i++)B.a[i][b][l]=(float)(g>>(b*(b-1)/2+i)&1);}};
 auto flp=[&]{if(!np)return;load(G,p,np);G.run(n,Y,10,.6,.25,14,.3,.1);for(int l=0;l<np;l++)if(!(G.lb[l]>=TP[l])){s2++;fwrite(&p[l],8,1,o);}np=0;};
 auto fl=[&]{if(!nq)return;load(F,q,nq);F.run(n,Y,5,1.0,.35);for(int l=0;l<nq;l++)if(!(F.lb[l]>=T[l])){s1++;p[np]=q[l];TP[np]=T[l];for(int i=0;i<K;i++)G.e[i][np]=F.e[i][l];G.y[np]=F.y[l];if(++np==LN)flp();}nq=0;};
 while(fread(&x,8,1,f)==1){if(idx++%st)continue;tot++;u32 adj[32]={0};for(int b=1;b<K;b++){u32 r=(x>>(b*(b-1)/2))&((1u<<b)-1);adj[b]|=r;for(u32 t=r;t;t&=t-1)adj[__builtin_ctz(t)]|=1u<<b;}
  T[nq]=2.0*K*(1-alphaR(adj,2047)/(double)n)+.01;q[nq]=x;if(++nq==LN)fl();}
 fl();flp();fclose(o);printf("n=%d tot %ld stage1 %ld kept %ld (%.4f)\n",n,tot,s1,s2,(double)s2/tot);}
