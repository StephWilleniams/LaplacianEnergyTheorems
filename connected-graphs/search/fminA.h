// batched lower bound for f(H)=min over diagonal W of ||A-W||_*  (= max tr(UA), ||U||<=1, diag U=0)
#pragma once
#include "simd.h"
template<int K,int SWP=5> struct FB{ alignas(64) float a[K][K][LN]; alignas(64) float w[K][LN]; float lb[LN]; bool warm=false; 
 // adj loaded into a (upper triangle, 0/1). iters: number of eigen-decompositions
 void run(int iters,float step,float eps,int it2=0,float st2=0,float ep2=0){ V A0[K][K],A[K][K],Q[K][K],W[K]; const V z=_mm512_setzero_ps(),one=_mm512_set1_ps(1);
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)A0[i][j]=_mm512_load_ps(a[i][j]);
  V dg[K],tot=z; for(int i=0;i<K;i++){dg[i]=z;for(int j=0;j<K;j++)if(j!=i)dg[i]=_mm512_add_ps(dg[i],i<j?A0[i][j]:A0[j][i]);tot=_mm512_add_ps(tot,dg[i]);}
  V db=_mm512_mul_ps(tot,_mm512_set1_ps(1.f/K)); for(int i=0;i<K;i++)W[i]=_mm512_sub_ps(_mm512_set1_ps(.66f),_mm512_fmadd_ps(db,_mm512_set1_ps(.041f),_mm512_mul_ps(dg[i],_mm512_set1_ps(.131f))));
  if(warm)for(int i=0;i<K;i++)W[i]=_mm512_load_ps(w[i]);
  V best=z;
  for(int it=0;it<iters+it2;it++){ if(it==iters){step=st2;eps=ep2;} for(int i=0;i<K;i++){for(int j=i+1;j<K;j++)A[i][j]=A0[i][j];A[i][i]=_mm512_sub_ps(z,W[i]);}
   jac<K,true>(A,Q,SWP);
   V s[K]; V e2=_mm512_set1_ps(eps*eps); V tr=z; for(int k=0;k<K;k++){V l=A[k][k]; s[k]=_mm512_div_ps(l,_mm512_sqrt_ps(_mm512_fmadd_ps(l,l,e2))); tr=_mm512_fmadd_ps(l,s[k],tr);}
   V mx=z,uw=z; for(int i=0;i<K;i++){V u=z;for(int k=0;k<K;k++)u=_mm512_fmadd_ps(_mm512_mul_ps(Q[i][k],Q[i][k]),s[k],u);
     uw=_mm512_fmadd_ps(u,W[i],uw); mx=_mm512_max_ps(mx,_mm512_abs_ps(u)); W[i]=_mm512_fmadd_ps(u,_mm512_set1_ps(step),W[i]);}
   // tr(UA) = tr(U(A-W)) + sum u W
   V v=_mm512_div_ps(_mm512_add_ps(tr,uw),_mm512_add_ps(one,mx)); best=_mm512_max_ps(best,v);hookF<K>(this,Q,s,v);
  } _mm512_storeu_ps(lb,best);for(int i=0;i<K;i++)_mm512_store_ps(w[i],W[i]);} };
