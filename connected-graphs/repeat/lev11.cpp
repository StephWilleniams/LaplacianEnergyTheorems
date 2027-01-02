// lev11 r0 r1 mod outdir TN limit_s : all graphs on 11 vertices from geng, part by part. Free test at T=22(1-alpha/TN); survivors: LE test at n=11, labelled tests for n=12,13,14.
// writes outdir/rNNNN.txt : lines "<n> g6" ; compares with /home/claude/s3/l11 (read only). Restartable: finished parts are skipped.
#include "core.h"
#include <unordered_set>
using namespace std;const int K=11;
static u64 key(const u32*N){u64 g=0;for(int j=1;j<K;j++)for(int i=0;i<j;i++)g|=(u64)(N[i]>>j&1)<<(j*(j-1)/2+i);return g;}
int main(int c,char**v){int r0=atoi(v[1]),r1=atoi(v[2]),mod=atoi(v[3]);string dir=v[4];double TN=atof(v[5]),lim=atof(v[6]);auto t0=chrono::steady_clock::now();
 for(int r=r0;r<r1;r++){char fn[200];snprintf(fn,200,"%s/r%04d.txt",dir.c_str(),r);if(FILE*t=fopen(fn,"r")){fclose(t);continue;}
  if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>lim)break;
  unordered_set<u64> kept;{char k[200];snprintf(k,200,"/home/claude/s3/l11/r%04d.bin",r);if(FILE*f=fopen(k,"rb")){u64 x;while(fread(&x,8,1,f)==1)kept.insert(x);fclose(f);}}
  char cmd[100];snprintf(cmd,100,"nauty-geng 11 %d/%d -q",r,mod);FILE*f=popen(cmd,"r");
  string tmp=string(fn)+".tmp";FILE*o=fopen(tmp.c_str(),"w");char b[64],s6[64];long tot=0,conn=0,s1=0,s2=0,nk=0,notin=0;long c11=0;double mincert=1e9;
  auto pr=[&](int n){return [&,n](const Gr&g){wr6(g.N,K,s6);fprintf(o,"%d %s\n",n,s6);};};
  LabQ<K,decltype(pr(0))> L12(12,0,pr(12)),L13(13,0,pr(13)),L14(14,0,pr(14));
  static Free<K> A,B;static struct{D a[K][K];}E;Gr qa[8],qb[8],qe[8];int na=0,nb=0,ne=0;
  auto fe=[&]{if(!ne)return;for(int l=ne;l<8;l++)put<K>(E,qe[0],l);D x=vmax(LElow<K>(E.a,14),LElow<K>(E.a,45));for(int l=0;l<ne;l++)if(!(x[l]>=2.0*(K-qe[l].al)+1e-5)){c11++;pr(11)(qe[l]);}ne=0;};
  auto fb=[&]{if(!nb)return;for(int l=nb;l<8;l++){put<K>(B,qb[0],l);B.T[l]=B.T[0];for(int i=0;i<K;i++)B.w[i][l]=B.w[i][0];}B.run(14,.8,.2,8,11);
    for(int l=0;l<nb;l++)if(!(B.best[l]>=B.T[l])){s2++;if(!kept.count(key(qb[l].N)))notin++;L12.add(qb[l]);L13.add(qb[l]);L14.add(qb[l]);qe[ne]=qb[l];put<K>(E,qb[l],ne);if(++ne==8)fe();}nb=0;};
  auto fa=[&]{if(!na)return;for(int l=na;l<8;l++){put<K>(A,qa[0],l);A.T[l]=A.T[0];}A.init();A.run(3,1.3,.9,6,7);
    for(int l=0;l<na;l++)if(!(A.best[l]>=A.T[l])){s1++;qb[nb]=qa[l];put<K>(B,qa[l],nb);B.T[nb]=A.T[l];for(int i=0;i<K;i++)B.w[i][nb]=A.w[i][l];if(++nb==8)fb();}na=0;};
  while(fgets(b,64,f)){Gr&g=qa[na];rd6(b,g.N);tot++;g.al=indep(g.N,2047);u32 S=1,P=0;while(S!=P){u32 q=S&~P;P=S;for(;q;q&=q-1)S|=g.N[__builtin_ctz(q)];}conn+=S==2047;
   put<K>(A,g,na);A.T[na]=22.0*(1-g.al/TN);if(++na==8)fa();}
  int rc=pclose(f);fa();fb();fe();L12.flush();L13.flush();L14.flush();fclose(o);if(rc){fprintf(stderr,"geng rc %d part %d\n",rc,r);return 1;}
  rename(tmp.c_str(),fn);FILE*lg=fopen((dir+"/log.txt").c_str(),"a");
  fprintf(lg,"%d tot %ld conn %ld s1 %ld free %ld theirkept %zu notintheirs %ld c11 %ld L12 %ld L13 %ld L14 %ld\n",r,tot,conn,s1,s2,kept.size(),notin,c11,L12.s2,L13.s2,L14.s2);fclose(lg);}}
