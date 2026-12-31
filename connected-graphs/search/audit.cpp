// For each float32 lower bound produced, rebuild U = Q s Q^T from the float Q,s in double, divide by a bound on ||U||, evaluate the bound in double; report max(float - double).
#include <immintrin.h>
typedef __m512 V; 
template<int K,class S> void hookL(S*self,int n,int Yi,V Q[K][K],V*s,V v);
template<int K,class S> void hookF(S*self,V Q[K][K],V*s,V v);
#include "labA.h"
#include "fminA.h"
#include <random>
double worstL=-1e9,worstF=-1e9,orth=0;long cnt=0;
template<int K> double defect(float q[K][K][LN],int l){double m=0;for(int a=0;a<K;a++){double r=0;for(int b=0;b<K;b++){double x=0;for(int i=0;i<K;i++)x+=(double)q[i][a][l]*q[i][b][l];r+=fabs(x-(a==b));}m=max(m,r);}return m;} // ||Q^TQ-I|| <= max row sum
template<int K> void get(V Q[K][K],V*s,V v,float q[K][K][LN],float sf[K][LN],float*vf){for(int i=0;i<K;i++){_mm512_storeu_ps(sf[i],s[i]);for(int j=0;j<K;j++)_mm512_storeu_ps(q[i][j],Q[i][j]);}_mm512_storeu_ps(vf,v);}
template<int K,class S> void hookL(S*S_,int n,int Yi,V Q[K][K],V*s,V v){static float q[K][K][LN],sf[K][LN],vf[LN];get<K>(Q,s,v,q,sf,vf);
 for(int l=0;l<LN;l++){double df=defect<K>(q,l);orth=max(orth,df);double nm=1+df; auto U=[&](int i,int j){double x=0;for(int k=0;k<K;k++)x+=(double)q[i][k][l]*sf[k][l]*q[j][k][l];return x/nm;};
  double m=0,tU=0,tr=0,u[K],deg[K]={0};for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)if(S_->a[i][j][l]>.5f){m++;deg[i]++;deg[j]++;tr-=2*U(i,j);}
  for(int i=0;i<K;i++){u[i]=U(i,i);tU+=u[i];tr+=deg[i]*u[i];}double tt=2.0/n*tU,r=tr-tt*m+min(0.0,-Yi*tt);for(int i=0;i<K;i++){double g=u[i]-tt;r+=min(S_->lo[i][l]*g,S_->hi[i][l]*g);}
  worstL=max(worstL,vf[l]-r);cnt++;}}
template<int K,class S> void hookF(S*S_,V Q[K][K],V*s,V v){static float q[K][K][LN],sf[K][LN],vf[LN];get<K>(Q,s,v,q,sf,vf);
 for(int l=0;l<LN;l++){double df=defect<K>(q,l);orth=max(orth,df);double nm=1+df;auto U=[&](int i,int j){double x=0;for(int k=0;k<K;k++)x+=(double)q[i][k][l]*sf[k][l]*q[j][k][l];return x/nm;};
  double tr=0,mx=0;for(int i=0;i<K;i++){mx=max(mx,fabs(U(i,i)));for(int j=i+1;j<K;j++)if(S_->a[i][j][l]>.5f)tr+=2*U(i,j);}worstF=max(worstF,vf[l]-tr/(1+mx));cnt++;}}
template<int K> void go(int reps,mt19937_64&R){static LAB<K> A,B;B.warm=true;static FB<K,4> F;static FB<K,5> G;G.warm=true;for(int r=0;r<reps;r++){int n=max(K+1,12+(int)(R()%4)),j=n-K;for(int l=0;l<LN;l++){double p=(R()%1000)/1000.;int ty=R()%3,a=1+R()%(K-1),pt=1+R()%6;for(int i=0;i<K;i++){A.lo[i][l]=B.lo[i][l]=0;A.hi[i][l]=B.hi[i][l]=j;for(int k=i+1;k<K;k++){bool e=ty==0?(R()%1000<1000*p):ty==1?((i<a)==(k<a)&&(i<a||i/pt!=k/pt)):((i<a)==(k<a)&&R()%10<8);A.a[i][k][l]=B.a[i][k][l]=F.a[i][k][l]=G.a[i][k][l]=e;}}}
  int Y=j*(j-1)/2;A.run(n,Y,5,1.0,.35);memcpy(B.e,A.e,sizeof A.e);memcpy(B.y,A.y,sizeof A.y);B.run(n,Y,10,.6,.25,14,.3,.1);F.run(3,1.4,.5);memcpy(G.w,F.w,sizeof F.w);G.run(8,.9,.3,16,.3,.1);}}
int main(){mt19937_64 R(7);go<11>(12000,R);printf("K=11 bounds %ld orth defect %.2e worst LAB %.2e worst FB %.2e\n",cnt,orth,worstL,worstF);go<12>(8000,R);go<13>(8000,R);printf("all bounds %ld orth defect %.2e worst LAB %.2e worst FB %.2e\n",cnt,orth,worstL,worstF);}
