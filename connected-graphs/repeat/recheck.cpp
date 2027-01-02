// recheck r TN iters : every graph of part r that s3 phase1 DISCARDED must satisfy f(H) >= 22(1-alpha/TN) (our own certified bound). Prints failures.
#include "core.h"
#include <unordered_set>
using namespace std;const int K=11;
int main(int c,char**v){int r=atoi(v[1]),mod=2000;double TN=atof(v[2]);int IT=atoi(v[3]);unordered_set<u64> kept;char k[200];snprintf(k,200,"/home/claude/s3/l11/r%04d.bin",r);FILE*f=fopen(k,"rb");u64 x;while(fread(&x,8,1,f)==1)kept.insert(x);fclose(f);
 snprintf(k,200,"nauty-geng 11 %d/%d -q",r,mod);f=popen(k,"r");static Free<K> A,B;Gr qa[8],qb[8];int na=0,nb=0;char b[64];long tot=0,dis=0,hard=0,fail=0,seen=0;double mn=1e9;
 auto fb=[&]{if(!nb)return;for(int l=nb;l<8;l++){put<K>(B,qb[0],l);B.T[l]=B.T[0];for(int i=0;i<K;i++)B.w[i][l]=B.w[i][0];}D best=dup(-1e9);D T=B.T;
   for(int s=0;s<IT;s++){B.run(40,.8/(1+s),.1/(1+s),8+s,13+2*s);best=vmax(best,B.best);if(Free<K>::done(best,T))break;}
   for(int l=0;l<nb;l++){mn=min(mn,best[l]-T[l]);if(!(best[l]>=T[l])){fail++;wr6(qb[l].N,K,k);printf("FAIL %d %s %.6f %.6f\n",r,k,(double)best[l],(double)T[l]);}}nb=0;};
 auto fa=[&]{if(!na)return;for(int l=na;l<8;l++){put<K>(A,qa[0],l);A.T[l]=A.T[0];}A.init();A.run(4,1.3,.8,6,8);
   for(int l=0;l<na;l++)if(!(A.best[l]>=A.T[l])){hard++;qb[nb]=qa[l];put<K>(B,qa[l],nb);B.T[nb]=A.T[l];for(int i=0;i<K;i++)B.w[i][nb]=A.w[i][l];if(++nb==8)fb();}na=0;};
 while(fgets(b,64,f)){Gr&g=qa[na];rd6(b,g.N);tot++;u64 q=0;for(int j=1;j<K;j++)for(int i=0;i<j;i++)q|=(u64)(g.N[i]>>j&1)<<(j*(j-1)/2+i);if(kept.count(q)){seen++;continue;}dis++;
  g.al=indep(g.N,2047);put<K>(A,g,na);A.T[na]=22.0*(1-g.al/TN);if(++na==8)fa();}
 pclose(f);fa();fb();printf("part %d TN %.0f graphs %ld kept-found %ld of %zu discarded %ld second-stage %ld FAIL %ld\n",r,TN,tot,seen,kept.size(),dis,hard,fail);}
