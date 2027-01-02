// reads l11/*.bin; (a) direct check LE<2tau at n=11, (b) refined free bound; write lists f11_nNN.bin for n=12..15
#include "fmin.h"
#include "eigd.h"
#include <chrono>
typedef unsigned long long ull; const int K=11;
static inline void unpack(ull g,u32*adj){for(int i=0;i<K;i++)adj[i]=0;for(int j=1;j<K;j++){u32 r=(g>>(j*(j-1)/2))&((1u<<j)-1);adj[j]|=r;for(u32 t=r;t;t&=t-1)adj[__builtin_ctz(t)]|=1u<<j;}}
static bool conn(const u32*a,int n){u32 s=1,f=1;while(f){int x=__builtin_ctz(f);f&=f-1;u32 y=a[x]&~s;s|=y;f|=y;}return s==(1u<<n)-1;}
int main(int c,char**v){int r0=atoi(v[1]),r1=atoi(v[2]);double lim=atof(v[3]);auto t0=chrono::steady_clock::now();static FB<K,4> F;
 // resume file
 int start=r0;if(FILE*p=fopen("p2.pos","r")){if(fscanf(p,"%d",&start)!=1)start=r0;fclose(p);}
 for(int r=start;r<r1;r++){if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>lim)break;
  char fn[100];snprintf(fn,100,"l11/r%04d.bin",r);FILE*f=fopen(fn,"rb");vector<ull>L;ull x;while(fread(&x,8,1,f)==1)L.push_back(x);fclose(f);
  vector<ull> o[16];double mins=1e9,minsc=1e9;long nv=0,nvc=0;string viol,mc;
  for(size_t b=0;b<L.size();b+=LN){int k=min((size_t)LN,L.size()-b);u32 adj[LN][32];int al[LN];
   for(int l=0;l<LN;l++){unpack(L[b+(l<k?l:0)],adj[l]);al[l]=alphaR(adj[l],2047);for(int j=1;j<K;j++)for(int i=0;i<j;i++)F.a[i][j][l]=adj[l][i]>>j&1;}
   // direct
   V A[K][K],Q[1][1];for(int i=0;i<K;i++){alignas(64) float t[LN];for(int l=0;l<LN;l++)t[l]=__builtin_popcount(adj[l][i]);A[i][i]=_mm512_load_ps(t);for(int j=i+1;j<K;j++)A[i][j]=_mm512_sub_ps(_mm512_setzero_ps(),_mm512_load_ps(F.a[i][j]));}
   V QQ[K][K];jac<K,false>(A,QQ,6);alignas(64) float mu[K][LN];for(int i=0;i<K;i++)_mm512_store_ps(mu[i],A[i][i]);
   for(int l=0;l<k;l++){int m=0;for(int i=0;i<K;i++)m+=__builtin_popcount(adj[l][i]);double d=(double)m/K,le=0;for(int i=0;i<K;i++)le+=fabs(mu[i][l]-d);double sl=le-2*(K-al[l]);
     if(sl<.05){sl=LEd(adj[l],K)-2*(K-al[l]);} bool co=conn(adj[l],K);
     if(sl<mins){mins=sl;} if(co&&sl<minsc){minsc=sl;mc=g6(adj[l],K);} if(sl<-1e-9){nv++;nvc+=co;viol+=" "+g6(adj[l],K);}}
   F.run(8,.9,.3,16,.3,.1);
   for(int l=0;l<k;l++)for(int n=12;n<=15;n++)if(!(F.lb[l]>=22*(1-al[l]/(double)n)+.01))o[n].push_back(L[b+l]);}
  for(int n=12;n<=15;n++){char fo[100];snprintf(fo,100,"f11_n%d.bin",n);FILE*g=fopen(fo,"ab");fwrite(o[n].data(),8,o[n].size(),g);fclose(g);}
  FILE*lg=fopen("p2.log","a");fprintf(lg,"%d %zu min %.9f minconn %.9f %s nviol %ld conn %ld | %zu %zu %zu %zu |%s\n",r,L.size(),mins,minsc,mc.c_str(),nv,nvc,o[12].size(),o[13].size(),o[14].size(),o[15].size(),viol.c_str());fclose(lg);
  FILE*p=fopen("p2.pos","w");fprintf(p,"%d",r+1);fclose(p);}}
