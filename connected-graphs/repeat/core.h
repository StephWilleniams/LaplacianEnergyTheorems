// Independent referee code. Double precision, 8 lanes. No eigenvalue solver: the contraction U is an odd polynomial of Z/R,
// R >= ||Z||, by Newton-Schulz Y <- Y(3I-Y^2)/2, which maps [-1,1] into [-1,1] with a maximum at 1, so that rounding does not accumulate:
// ||Y||<=1+d gives ||p(Y)||<=1 and the computed U satisfies ||U|| <= 1 + (local rounding of the last step) <= 1+1e-12.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
typedef unsigned u32; typedef unsigned long long u64;
static const int W8=8; typedef double D __attribute__((vector_size(64)));
static const double SAFE=1e-7;   // subtracted from every lower bound
static inline D dup(double x){return D{x,x,x,x,x,x,x,x};}
static inline D vmin(D a,D b){return a<b?a:b;} static inline D vmax(D a,D b){return a>b?a:b;} static inline D vabs(D a){return a<0?-a:a;}
static inline D vsqrt(D a){D r;for(int l=0;l<8;l++)r[l]=std::sqrt(a[l]);return r;}
template<int K> static inline void polar(D Y[K][K],int steps){ // Y symmetric on entry, Z unscaled
  D R=dup(0),F=dup(0);for(int i=0;i<K;i++){D r=dup(0);for(int j=0;j<K;j++){r+=vabs(Y[i][j]);F+=Y[i][j]*Y[i][j];}R=vmax(R,r);}
  D s=(1.0-1e-12)/(vmin(R,vsqrt(F))+1e-30);for(int i=0;i<K;i++)for(int j=0;j<K;j++)Y[i][j]*=s;
  D S[K][K],P[K][K];
  for(int t=0;t<steps;t++){
    for(int i=0;i<K;i++)for(int j=i;j<K;j++){D x=dup(0);for(int k=0;k<K;k++)x+=Y[i][k]*Y[j][k];x=-0.5*x;if(i==j)x+=1.5;S[i][j]=S[j][i]=x;}
    for(int i=0;i<K;i++)for(int j=i;j<K;j++){D x=dup(0);for(int k=0;k<K;k++)x+=Y[i][k]*S[j][k];P[i][j]=P[j][i]=x;}
    memcpy(Y,P,sizeof P);}
}
// free test: f(H) >= tr(UA)/(1+max|U_ii|)
template<int K> struct Free{ D a[K][K],w[K],T,best;
  static bool done(D b,D T){for(int l=0;l<8;l++)if(!(b[l]>=T[l]))return false;return true;}
  void init(){D dg[K],av=dup(0);for(int i=0;i<K;i++){dg[i]=dup(0);for(int j=0;j<K;j++)dg[i]+=a[i][j];av+=dg[i];}av/=(double)K;
    for(int i=0;i<K;i++)w[i]=0.65-0.04*av-0.13*dg[i];}
  void run(int it,double st0,double st1,int ns0,int ns1){best=dup(-1e9);
    for(int t=0;t<it;t++){double st=st0+(st1-st0)*t/std::max(1,it-1);D Y[K][K];for(int i=0;i<K;i++){for(int j=0;j<K;j++)Y[i][j]=a[i][j];Y[i][i]=-w[i];}
      polar<K>(Y,ns0+(ns1-ns0)*t/std::max(1,it-1));
      D tr=dup(0),mx=dup(0);for(int i=0;i<K;i++){mx=vmax(mx,vabs(Y[i][i]));for(int j=i+1;j<K;j++)tr+=Y[i][j]*a[i][j];}
      best=vmax(best,2.0*tr/(1.0+mx)-SAFE); if(done(best,T))return; for(int i=0;i<K;i++)w[i]+=st*Y[i][i];}}};
// labelled test for target n: g(H) >= tr(U L_H) - t m + sum_i min(0, j g_i) + min(0, -t Ymax), t=(2/n)trU, g_i=U_ii-t
template<int K> struct Lab{ D a[K][K],e[K],y,T,best,dg[K],m; int n,j;double Ym; void set(int n_){n=n_;j=n-K;Ym=j*(j-1)/2;}
  void degs(){m=dup(0);for(int i=0;i<K;i++){dg[i]=dup(0);for(int k=0;k<K;k++)dg[i]+=a[i][k];m+=dg[i];}m*=0.5;}
  void init(){degs();D av=2.0*m/(double)K;for(int i=0;i<K;i++)e[i]=vmin(dup(j),vmax(dup(0),0.5*j+0.85*(av-dg[i])));y=dup(Ym/2);}
  void run(int it,double st0,double st1,int ns0,int ns1){degs();best=dup(-1e9);
    for(int t=0;t<it;t++){double st=st0+(st1-st0)*t/std::max(1,it-1);D s=m+y;for(int i=0;i<K;i++)s+=e[i];D d=s*(2.0/n);
      D Y[K][K];for(int i=0;i<K;i++){for(int k=0;k<K;k++)Y[i][k]=-a[i][k];Y[i][i]=dg[i]+e[i]-d;}
      polar<K>(Y,ns0+(ns1-ns0)*t/std::max(1,it-1));
      D trL=dup(0),trU=dup(0);for(int i=0;i<K;i++){trU+=Y[i][i];trL+=dg[i]*Y[i][i];for(int k=i+1;k<K;k++)trL-=2.0*a[i][k]*Y[i][k];}
      D tt=trU*(2.0/n),v=trL-tt*m+vmin(dup(0),-tt*Ym);
      for(int i=0;i<K;i++){D g=Y[i][i]-tt;v+=vmin(dup(0),(double)j*g);e[i]=vmin(dup(j),vmax(dup(0),e[i]-st*g));}
      y=vmin(dup(Ym),vmax(dup(0),y+4*st*tt));best=vmax(best,v-SAFE);if(Free<K>::done(best,T))return;}}};
// LE lower bound: tr(U X)
template<int K> static D LElow(D a[K][K],int ns){D dg[K],av=dup(0),Y[K][K];for(int i=0;i<K;i++){dg[i]=dup(0);for(int k=0;k<K;k++)dg[i]+=a[i][k];av+=dg[i];}av/=(double)K;
  for(int i=0;i<K;i++){for(int k=0;k<K;k++)Y[i][k]=-a[i][k];Y[i][i]=dg[i]-av;}polar<K>(Y,ns);
  D r=dup(0);for(int i=0;i<K;i++){r+=Y[i][i]*(dg[i]-av);for(int k=i+1;k<K;k++)r-=2.0*a[i][k]*Y[i][k];}return r-SAFE;}
static int indep(const u32*N,u32 c){int r=0;while(c){int v=__builtin_ctz(c);u32 nb=N[v]&c;c&=c-1;if(!nb){r++;continue;}if(!(nb&(nb-1))){r++;c&=~nb;continue;}
  return r+std::max(1+indep(N,c&~nb),indep(N,c));}return r;}
static int rd6(const char*s,u32*N){int n=s[0]-63,k=0;for(int i=0;i<n;i++)N[i]=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1)N[i]|=1u<<j,N[j]|=1u<<i;return n;}
static void wr6(const u32*N,int n,char*o){int k=0;int L=(n*(n-1)/2+5)/6;*o++=63+n;memset(o,63,L);for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if(N[i]>>j&1)o[k/6]+=1<<(5-k%6);o[L]=0;}
struct Gr{u32 N[16];int al;};
template<int K,class B> static void put(B&b,const Gr&g,int l){for(int i=0;i<K;i++)for(int k=0;k<K;k++)b.a[i][k][l]=g.N[i]>>k&1;}
// queue that runs Lab in stages; survivors go to out
template<int K,class Out> struct LabQ{ int n;double DEL;Lab<K> A,B;Gr qa[8],qb[8];int na=0,nb=0;Out out;long s1=0,s2=0;
  LabQ(int n_,double DEL_,Out o):n(n_),DEL(DEL_),out(o){A.set(n);B.set(n);}
  double thr(int al){return 2.0*K*(1-al/(double)n)+DEL*K/n;}
  void add(const Gr&g){qa[na]=g;put<K>(A,g,na);A.T[na]=thr(g.al);if(++na==8)fa();}
  void fa(){if(!na)return;for(int l=na;l<8;l++){put<K>(A,qa[0],l);A.T[l]=A.T[0];}A.init();A.run(6,1.0,.8,6,8);
    for(int l=0;l<na;l++)if(!(A.best[l]>=A.T[l])){s1++;qb[nb]=qa[l];put<K>(B,qa[l],nb);B.T[nb]=A.T[l];for(int i=0;i<K;i++)B.e[i][nb]=A.e[i][l];B.y[nb]=A.y[l];if(++nb==8)fb();}na=0;}
  void fb(){if(!nb)return;for(int l=nb;l<8;l++){put<K>(B,qb[0],l);B.T[l]=B.T[0];for(int i=0;i<K;i++)B.e[i][l]=B.e[i][0];B.y[l]=B.y[0];}B.run(30,.7,.15,8,12);
    for(int l=0;l<nb;l++)if(!(B.best[l]>=B.T[l])){s2++;out(qb[l]);}nb=0;}
  void flush(){fa();fb();}};
