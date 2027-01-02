// batched labelled lower bound: min over e in [lo_i,hi_i]^K, y in [0,Y] of ||L_S+diag(e)-d||_*, d=(2/n)(m_S+sum e+y)
// valid for ANY contraction U: LB = tr(U L_S) - (2/n) m_S trU + sum min(lo g_i, hi g_i) + min(0,-Y(2/n)trU), g_i=U_ii-(2/n)trU
#pragma once
#include "simd.h"
template<int K,int SWP=4> struct LAB{ alignas(64) float a[K][K][LN]; alignas(64) float lo[K][LN],hi[K][LN],e[K][LN],y[LN]; float lb[LN]; bool warm=false;
 void run(int n,int Yi,int it1,float st1,float ep1,int it2=0,float st2=0,float ep2=0){
  const V z=_mm512_setzero_ps(),one=_mm512_set1_ps(1),tn=_mm512_set1_ps(2.f/n),Y=_mm512_set1_ps((float)Yi); V A0[K][K],A[K][K],Q[K][K],E[K],D[K],l[K],h[K],y0;
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)A0[i][j]=_mm512_sub_ps(z,_mm512_load_ps(a[i][j]));
  V ms=z; for(int i=0;i<K;i++){D[i]=z;for(int j=0;j<K;j++)if(j!=i)D[i]=_mm512_sub_ps(D[i],i<j?A0[i][j]:A0[j][i]);ms=_mm512_add_ps(ms,D[i]);l[i]=_mm512_load_ps(lo[i]);h[i]=_mm512_load_ps(hi[i]);}
  ms=_mm512_mul_ps(ms,_mm512_set1_ps(.5f));
  if(warm){for(int i=0;i<K;i++)E[i]=_mm512_load_ps(e[i]);y0=_mm512_load_ps(y);}
  else{ y0=_mm512_mul_ps(Y,_mm512_set1_ps(.5f)); for(int i=0;i<K;i++)E[i]=_mm512_mul_ps(_mm512_add_ps(l[i],h[i]),_mm512_set1_ps(.5f)); // level the degrees a little
   V av=z;for(int i=0;i<K;i++)av=_mm512_add_ps(av,_mm512_add_ps(D[i],E[i]));av=_mm512_mul_ps(av,_mm512_set1_ps(1.f/K));
   for(int i=0;i<K;i++)E[i]=_mm512_min_ps(h[i],_mm512_max_ps(l[i],_mm512_add_ps(E[i],_mm512_mul_ps(_mm512_set1_ps(.85f),_mm512_sub_ps(av,_mm512_add_ps(D[i],E[i])))))); }
  V best=z; float step=st1,eps=ep1;
  for(int it=0;it<it1+it2;it++){ if(it==it1){step=st2;eps=ep2;}
   V sm=_mm512_add_ps(ms,y0);for(int i=0;i<K;i++)sm=_mm512_add_ps(sm,E[i]);V d=_mm512_mul_ps(tn,sm);
   for(int i=0;i<K;i++){for(int j=i+1;j<K;j++)A[i][j]=A0[i][j];A[i][i]=_mm512_sub_ps(_mm512_add_ps(D[i],E[i]),d);}
   jac<K,true>(A,Q,SWP);
   V s[K],tr=z,e2=_mm512_set1_ps(eps*eps);for(int k=0;k<K;k++){V x=A[k][k];s[k]=_mm512_div_ps(x,_mm512_sqrt_ps(_mm512_fmadd_ps(x,x,e2)));tr=_mm512_fmadd_ps(x,s[k],tr);}
   V U[K],tU=z,v=tr;for(int i=0;i<K;i++){V u=z;for(int k=0;k<K;k++)u=_mm512_fmadd_ps(_mm512_mul_ps(Q[i][k],Q[i][k]),s[k],u);U[i]=u;tU=_mm512_add_ps(tU,u);v=_mm512_fnmadd_ps(u,E[i],v);}
   v=_mm512_fmadd_ps(d,tU,v); V tt=_mm512_mul_ps(tn,tU); v=_mm512_fnmadd_ps(tt,ms,v);
   v=_mm512_add_ps(v,_mm512_min_ps(z,_mm512_sub_ps(z,_mm512_mul_ps(Y,tt))));
   for(int i=0;i<K;i++){V g=_mm512_sub_ps(U[i],tt);v=_mm512_add_ps(v,_mm512_min_ps(_mm512_mul_ps(l[i],g),_mm512_mul_ps(h[i],g)));
     E[i]=_mm512_min_ps(h[i],_mm512_max_ps(l[i],_mm512_fnmadd_ps(_mm512_set1_ps(step),g,E[i])));}
   y0=_mm512_min_ps(Y,_mm512_max_ps(z,_mm512_fmadd_ps(_mm512_set1_ps(step*4),tt,y0)));
   best=_mm512_max_ps(best,v);hookL<K>(this,n,Yi,Q,s,v);}
  _mm512_storeu_ps(lb,best);for(int i=0;i<K;i++)_mm512_store_ps(e[i],E[i]);_mm512_store_ps(y,y0);}
};
