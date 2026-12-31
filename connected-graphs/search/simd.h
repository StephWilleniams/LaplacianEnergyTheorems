// batched Jacobi for symmetric N x N, W lanes of float (AVX-512)
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <algorithm>
#include <vector>
#include <string>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
typedef __m512 V; static const int LN=16;
template<int K,bool VEC> static inline void jac(V A[K][K],V Q[K][K],int sweeps){ 
  const V one=_mm512_set1_ps(1),two=_mm512_set1_ps(2),eps=_mm512_set1_ps(1e-20f),zero=_mm512_setzero_ps();
  if(VEC)for(int i=0;i<K;i++)for(int j=0;j<K;j++)Q[i][j]=i==j?one:zero;
  for(int s=0;s<sweeps;s++)for(int p=0;p<K-1;p++)for(int q=p+1;q<K;q++){
    V apq=A[p][q]; V d=_mm512_sub_ps(A[q][q],A[p][p]);
    // t = 2apq*sgn(d) / (|d|+sqrt(d^2+4apq^2))
    V tw=_mm512_mul_ps(two,apq); V r=_mm512_sqrt_ps(_mm512_fmadd_ps(d,d,_mm512_fmadd_ps(tw,tw,eps)));
    __mmask16 neg=_mm512_cmp_ps_mask(d,zero,_CMP_LT_OQ);
    V den=_mm512_add_ps(_mm512_abs_ps(d),r); V t=_mm512_div_ps(tw,den); t=_mm512_mask_sub_ps(t,neg,zero,t);
    V c=_mm512_div_ps(one,_mm512_sqrt_ps(_mm512_fmadd_ps(t,t,one))); V sn=_mm512_mul_ps(t,c);
    A[p][p]=_mm512_fnmadd_ps(t,apq,A[p][p]); A[q][q]=_mm512_fmadd_ps(t,apq,A[q][q]); A[p][q]=zero;
    #define ROT(x,y) {V X=x,Y=y; x=_mm512_fmsub_ps(c,X,_mm512_mul_ps(sn,Y)); y=_mm512_fmadd_ps(sn,X,_mm512_mul_ps(c,Y));}
    for(int k=0;k<p;k++)ROT(A[k][p],A[k][q]) for(int k=p+1;k<q;k++)ROT(A[p][k],A[k][q]) for(int k=q+1;k<K;k++)ROT(A[p][k],A[q][k])
    if(VEC)for(int k=0;k<K;k++)ROT(Q[k][p],Q[k][q])
  }
}
static int alphaR(const u32*adj,u32 c){ if(!c)return 0; int best=-1,bv=0;
 for(u32 t=c;t;t&=t-1){int v=__builtin_ctz(t);int dg=__builtin_popcount(adj[v]&c); if(dg<=1)return 1+alphaR(adj,c&~(adj[v]|(1u<<v))); if(dg>best){best=dg;bv=v;}}
 if(best==2){int r=0;while(c){int v=__builtin_ctz(c);u32 comp=1u<<v,f=comp;while(f){int w=__builtin_ctz(f);f&=f-1;u32 nn=adj[w]&c&~comp;comp|=nn;f|=nn;}r+=__builtin_popcount(comp)/2;c&=~comp;}return r;}
 int a=1+alphaR(adj,c&~(adj[bv]|(1u<<bv))); int b=alphaR(adj,c&~(1u<<bv)); return max(a,b);}
static int parse6(const char*s,u32*adj){int n=s[0]-63;for(int i=0;i<n;i++)adj[i]=0;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}return n;}
static string g6(const u32*a,int n){string s(1,char(63+n));int k=0,b=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){b=b*2+(a[i]>>j&1);if(++k%6==0){s+=char(63+b);b=0;}}if(k%6)s+=char(63+(b<<(6-k%6)));return s;}
