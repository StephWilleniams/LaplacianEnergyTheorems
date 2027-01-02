// Phase 1. All graphs H on 11 vertices (geng). f(H)=min_W ||A-W||_* >= tr(UA)/(1+max|U_ii|).
// Keep H unless the lower bound is >= 22(1-alpha/15)+0.01.  usage: phase1 rstart rend mod outdir
// record: 55 bits, bit index of pair (i<j) = j(j-1)/2+i
#include "fmin.h"
#include <chrono>
const double TN=15; const int K=11; typedef unsigned long long ull;
static inline void unpack(ull g,u32*adj){for(int i=0;i<K;i++)adj[i]=0;for(int j=1;j<K;j++){u32 r=(g>>(j*(j-1)/2))&((1u<<j)-1);adj[j]|=r;for(u32 t=r;t;t&=t-1)adj[__builtin_ctz(t)]|=1u<<j;}}
int main(int c,char**v){int r0=atoi(v[1]),r1=atoi(v[2]),mod=atoi(v[3]);string dir=v[4];double lim=c>5?atof(v[5]):540; auto t0=chrono::steady_clock::now();
 static FB<K,4> F1,F2; static FB<K,5> F3; F2.warm=F3.warm=true; const double MG=0.01;
 for(int r=r0;r<r1;r++){ char fn[200];snprintf(fn,200,"%s/r%04d.bin",dir.c_str(),r); if(FILE*t=fopen(fn,"rb")){fclose(t);continue;}
  if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>lim)break;
  char cmd[100];snprintf(cmd,100,"taskset -c 1 nauty-geng 11 %d/%d -q",r,mod);FILE*f=popen(cmd,"r");static char ibuf[1<<20];setvbuf(f,ibuf,_IOFBF,1<<20);
  vector<ull> out; ull q1[LN],q2[LN],q3[LN];double T1[LN],T2[LN],T3[LN];int n1=0,n2=0,n3=0;long tot=0,conn=0,s1=0,s2=0;char b[64];
  auto load=[&](auto&F,ull*q,int n){for(int l=0;l<LN;l++){ull g=q[l<n?l:0];for(int j=1;j<K;j++)for(int i=0;i<j;i++)F.a[i][j][l]=(float)(g>>(j*(j-1)/2+i)&1);}};
  auto fl3=[&]{if(!n3)return;load(F3,q3,n3);F3.run(8,.7,.25,8,.3,.1);for(int l=0;l<n3;l++)if(!(F3.lb[l]>=T3[l]))out.push_back(q3[l]);n3=0;};
  auto fl2=[&]{if(!n2)return;load(F2,q2,n2);F2.run(3,1,.3);for(int l=0;l<n2;l++)if(!(F2.lb[l]>=T2[l])){s2++;q3[n3]=q2[l];for(int i=0;i<K;i++)F3.w[i][n3]=F2.w[i][l];T3[n3++]=T2[l];if(n3==LN)fl3();}n2=0;};
  auto fl1=[&]{if(!n1)return;load(F1,q1,n1);F1.run(3,1.4,.5);for(int l=0;l<n1;l++)if(!(F1.lb[l]>=T1[l])){s1++;q2[n2]=q1[l];for(int i=0;i<K;i++)F2.w[i][n2]=F1.w[i][l];T2[n2++]=T1[l];if(n2==LN)fl2();}n1=0;};
  while(fgets(b,64,f)){tot++;ull g=0;int k=0;for(int w=0;w<10;w++){int x=b[1+w]-63;for(int t=5;t>=0&&k<55;t--,k++)g|=(ull)(x>>t&1)<<k;}
   u32 adj[32];unpack(g,adj);u32 s=1,fr=1;while(fr){int x=__builtin_ctz(fr);fr&=fr-1;u32 y=adj[x]&~s;s|=y;fr|=y;}conn+=s==2047;
   int al=alphaR(adj,2047);q1[n1]=g;T1[n1++]=22*(1-al/TN)+MG;if(n1==LN)fl1();}
  fl1();fl2();fl3();pclose(f);
  string tmp=string(fn)+".tmp";FILE*o=fopen(tmp.c_str(),"wb");fwrite(out.data(),8,out.size(),o);fclose(o);rename(tmp.c_str(),fn);
  FILE*lg=fopen((dir+"/log.txt").c_str(),"a");fprintf(lg,"%d %ld %ld %ld %ld %zu\n",r,tot,conn,s1,s2,out.size());fclose(lg);
 }}
