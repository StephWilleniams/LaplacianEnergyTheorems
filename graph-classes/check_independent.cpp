// Independent exact checker for Theorem F, written from PROOF_S2.md 6.3-6.5 only.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <fstream>
#include <sstream>
#include <iostream>
#include <map>
#include <set>
#include <algorithm>
#include <cmath>
using namespace std;
typedef _BitInt(768) B;
static const int EB=16;
static B U,S;                // U: scale for p,m,t ; S: scale for constants
static B PU[24],PS[12]; static int lgU,lgS;
#define DIE(x) do{printf("FAIL %s\n",x);exit(1);}while(0)
struct N{B v;int u,s,b;};    // value v/(U^u S^s), |v|<2^b
static inline N mul(const N&x,const N&y){N r;r.v=x.v*y.v;r.u=x.u+y.u;r.s=x.s+y.s;r.b=x.b+y.b;if(r.b>760||r.u>=24||r.s>=12)DIE("ovf");return r;}
static inline N lift(N x,int u,int s){while(x.u<u){x.v*=U;x.u++;x.b+=lgU;}while(x.s<s){x.v*=S;x.s++;x.b+=lgS;}if(x.b>760)DIE("ovf");return x;}
static inline N add(const N&x,const N&y,int sg=1){int u=max(x.u,y.u),s=max(x.s,y.s);N a=lift(x,u,s),b=lift(y,u,s);a.v+=sg>0?b.v:-b.v;a.b=max(a.b,b.b)+1;return a;}
static N operator*(const N&a,const N&b){return mul(a,b);} static N operator+(const N&a,const N&b){return add(a,b);} static N operator-(const N&a,const N&b){return add(a,b,-1);}
struct Q{long long n,d;};
static long long g(long long a,long long b){a=llabs(a);b=llabs(b);while(b){long long t=a%b;a=b;b=t;}return a;}
static Q rd(const string&s){size_t k=s.find('/');Q q;q.n=stoll(s.substr(0,k));q.d=k==string::npos?1:stoll(s.substr(k+1));if(q.d<=0)DIE("den");long long h=g(q.n,q.d);if(h){q.n/=h;q.d/=h;}return q;}
static bool eq(Q a,Q b){return (__int128)a.n*b.d==(__int128)b.n*a.d;} static bool le(Q a,Q b){return (__int128)a.n*b.d<=(__int128)b.n*a.d;}
static Q sub(Q a,Q b){Q r{a.n*b.d-b.n*a.d,a.d*b.d};long long h=g(r.n,r.d);if(h){r.n/=h;r.d/=h;}return r;}
static Q mq(Q a,Q b){Q r{a.n*b.n,a.d*b.d};long long h=g(r.n,r.d);if(h){r.n/=h;r.d/=h;}return r;}
static int bits(B v){if(v<0)v=-v;int b=0;while(v){v/=2;b++;}return b+1;}
static N C(Q q){B n=S*q.n; if(n%q.d!=0)DIE("const scale");N r;r.v=n/q.d;r.u=0;r.s=1;r.b=bits(r.v);return r;}
static N C(long long n,long long d=1){return C(Q{n,d});}
struct Cell{vector<int>deg;Q plo,phi,mlo,mhi;Q c[16];N nc[16];};
enum{K0,K1,L0,L1,L2,Q0,Q1,Q2,R0,R1,SS,LL,MM,YY,ZZ,WW};
static vector<Cell> cells; static Q a,b,PM,PN,tl,th; static N na,nb,n1b,nPM,nPN;
static bool ge0(Q x){return x.n>=0;}
struct Vx{N p,m,mu,nu,D,G,ap,k,l,q,r; int sg;};
static N aff(const N&c0,const N&c1,const N&p){return c0+c1*p;}
static Vx vert(const Cell&c,const N&p,const N&m){Vx v;v.p=p;v.m=m;v.sg=ge0(c.plo)?1:-1;
  if(v.sg>0){v.mu=m+p;v.nu=m;v.D=v.mu;v.ap=p;}else{v.mu=m;v.nu=m-p;v.D=v.nu;v.ap=N{0,0,0,1}-p;}
  v.G=n1b*v.mu+nb*v.nu; v.k=aff(c.nc[K0],c.nc[K1],p); v.l=aff(c.nc[L0],c.nc[L1],p)+c.nc[L2]*m; v.q=aff(c.nc[Q0],c.nc[Q1],p)+c.nc[Q2]*m; v.r=aff(c.nc[R0],c.nc[R1],p);return v;}
// D_u * e(u;v)
static N one,two;
static N eD(const Cell&c,int d,const Vx&u,const Vx&v,const N&t,const N&t1,const N*th,const N&y,const N&z,const N&x,const N&dm1){
  const N*M=c.nc; const N&D=u.D; N t2=t*t,s2=t1*t1,Dx=D*x;
  N e=M[WW]*((u.G*x+v.G-na)*D);
  e=e+u.k*(t*t1-u.m*Dx);
  N nr=(v.nu*D+v.p*Dx), nq=(v.mu*D-v.p*Dx);
  e=e-u.l*(nr-t2); e=e-u.q*(nq-s2);
  const N&s=M[SS];
  if(u.sg<0) e=e-u.r*(u.m*nr-u.m*t2-u.ap*(two*s*t-s*s));
  else       e=e-u.r*(u.m*nq-u.m*s2-u.ap*(two*s*t1-s*s));
  e=e+M[LL]*(th[0]*(t2-v.nu*D)-nPM*Dx);
  e=e+M[MM]*(th[1]*(s2-v.mu*D)-nPN*Dx);
  if(d>0&&d<13){
    e=e+M[YY]*((th[2]*(two*y*t1-y*y*(v.nu+dm1*v.mu))-u.nu*x)*D);
    e=e+M[ZZ]*((th[3]*(two*z*t-z*z*(v.mu+dm1*v.nu))-u.mu*x)*D);}
  return e;}
static long long nleaf=0; static int maxdepth=0; static double minB=1e99;
struct It{B lo,hi;};
static ifstream tf; static int YU=256;
static N var(B x){return N{x,1,0,lgU+3};}
static void leaf(istringstream&is,const Cell&cu,int du,const Cell&cv,int dv,It*box){
  long long r[18];for(int i=0;i<18;i++)if(!(is>>r[i]))DIE("leaf short");long long ex;if(is>>ex)DIE("leaf long");
  for(int i=0;i<6;i++)if(r[i]<0)DIE("y<0");for(int i=6;i<14;i++)if(r[i]<0||r[i]>4096)DIE("theta");
  N yy[6],thu[4],thv[4];for(int i=0;i<6;i++)yy[i]=C(r[i],4096);for(int i=0;i<4;i++){thu[i]=C(r[6+i],4096);thv[i]=C(r[10+i],4096);}
  N y0=C(r[14],YU),z0=C(r[15],YU),y1=C(r[16],YU),z1=C(r[17],YU);
  N xu=du?C(1,du):C(0),xv=dv?C(1,dv):C(0),du1=C(du?du-1:0),dv1=C(dv?dv-1:0);
  B gr[5][3];for(int i=0;i<5;i++){B s=box[i].lo+box[i].hi;if(s%2!=0)DIE("grid");gr[i][0]=box[i].lo;gr[i][1]=s/2;gr[i][2]=box[i].hi;}
  Vx Vu[3][3],Vv[3][3];for(int i=0;i<3;i++)for(int j=0;j<3;j++){Vu[i][j]=vert(cu,var(gr[0][i]),var(gr[1][j]));Vv[i][j]=vert(cv,var(gr[2][i]),var(gr[3][j]));}
  static N F[243];int ix=0,mu=0,ms=0;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)for(int l=0;l<3;l++)for(int h=0;h<3;h++){
    const Vx&u=Vu[i][j],&v=Vv[k][l];N t=var(gr[4][h]),t1=one-t;
    N DD=u.D*v.D;
    N f=eD(cu,du,u,v,t,t1,thu,y0,z0,xu,du1)*v.D+eD(cv,dv,v,u,t,t1,thv,y1,z1,xv,dv1)*u.D;
    f=f-(yy[0]+yy[4]*DD)*(u.mu*v.mu-t*t)-(yy[1]+yy[5]*DD)*(u.nu*v.nu-t1*t1)-yy[2]*(na-u.G)-yy[3]*(na-v.G);
    F[ix++]=f;mu=max(mu,f.u);ms=max(ms,f.s);}
  static B w[243];for(int i=0;i<243;i++){N f=lift(F[i],mu,ms);if(f.b>745)DIE("ovf2");w[i]=f.v;}
  // Bernstein c1 = 2 f(mid) - (f0+f2)/2 ; multiply by 2 per variable: coefficients (2f0, 4fm-f0-f2, 2f2)
  for(int st=1;st<243;st*=3)for(int i=0;i<243;i++)if((i/st)%3==0){B f0=w[i],f1=w[i+st],f2=w[i+2*st];w[i]=2*f0;w[i+st]=4*f1-f0-f2;w[i+2*st]=2*f2;}
  for(int i=0;i<243;i++)if(w[i]<0){printf("negative coefficient, leaf %lld\n",nleaf);DIE("leaf");}
  nleaf++;}
static void walk(const Cell&cu,int du,const Cell&cv,int dv,It*box,int dep){
  maxdepth=max(maxdepth,dep);string ln;if(!getline(tf,ln))DIE("eof");istringstream is(ln);string c;is>>c;
  if(c=="L"){leaf(is,cu,du,cv,dv,box);return;}
  if(c!="S")DIE("tree");int k;if(!(is>>k)||k<0||k>4)DIE("var");
  It sv=box[k];B s=sv.lo+sv.hi;if(s%2!=0)DIE("split depth");B m=s/2;
  box[k].hi=m;walk(cu,du,cv,dv,box,dep+1);box[k]=It{m,sv.hi};walk(cu,du,cv,dv,box,dep+1);box[k]=sv;}
static B toU(Q q){B n=U*q.n;if(n%q.d!=0)DIE("U scale");return n/q.d;}
static void coverage(int dmax,bool two_){ // two_: hypothesis p>=d-4 ; else all p, degrees 2..12 and [13,inf)
  vector<int> ds;if(two_)for(int d=2;d<=5;d++)ds.push_back(d);else{for(int d=2;d<=13;d++)ds.push_back(d);ds.push_back(0);}
  for(int d:ds){Q lo=two_?Q{d-4,1}:Q{-2,1};if(!le(Q{-2,1},lo))lo=Q{-2,1};
    Q cur=lo;while(!le(PM,cur)){bool ok=false;for(auto&c:cells)if(count(c.deg.begin(),c.deg.end(),d)&&le(c.plo,cur)&&!le(c.phi,cur)){
        // state region: m in [0, a-(1-b)p] (p>=0), [0,a-b|p|] (p<=0) over cell
        Q bd=ge0(c.plo)?sub(a,mq(sub(Q{1,1},b),c.plo)):sub(a,mq(b,Q{-c.phi.n,c.phi.d}));
        if(c.mlo.n!=0||!le(bd,c.mhi))DIE("m coverage");cur=c.phi;ok=true;break;}
      if(!ok)DIE("p coverage");}}
  printf("coverage ok\n");}
int main(int ac,char**av){
  ifstream f(av[1]);bool two_=atoi(av[2]);YU=atoi(av[3]);
  U=210;for(int i=0;i<EB;i++)U*=2;S=(B)4096*625*9*7*11*13;lgU=bits(U);lgS=bits(S);
  string ln;getline(f,ln);{istringstream is(ln);string s;Q*q[6]={&a,&b,&PM,&PN,&tl,&th};for(int i=0;i<6;i++){is>>s;*q[i]=rd(s);}}
  if(!eq(a,mq(Q{2,1},b))||!eq(mq(PM,sub(Q{1,1},b)),a)||!eq(mq(PN,b),a)||!eq(th,PM)||!eq(tl,sub(Q{1,1},PN)))DIE("constants");
  if(!(two_?eq(a,Q{6,7}):eq(a,Q{4,5})))DIE("a");
  if(!le(mq(Q{2,1},b),mq(Q{2,1},sub(Q{1,1},b))))DIE("b<=1/2");
  na=C(a);nb=C(b);n1b=C(sub(Q{1,1},b));nPM=C(PM);nPN=C(PN);one=C(1);two=C(2);
  int nc;f>>nc;getline(f,ln);
  for(int i=0;i<nc;i++){getline(f,ln);istringstream is(ln);int m;is>>m;Cell c;c.deg.resize(m);for(int&d:c.deg)is>>d;string s;Q*q[4]={&c.plo,&c.phi,&c.mlo,&c.mhi};for(int j=0;j<4;j++){is>>s;*q[j]=rd(s);}
    for(int j=0;j<16;j++){if(!(is>>s))DIE("cell short");c.c[j]=rd(s);c.nc[j]=C(c.c[j]);}if(is>>s)DIE("cell long");
    if(!(c.phi.n<=0||c.plo.n>=0))DIE("sign change in cell");
    bool big=false;for(int d:c.deg){if(d!=0&&d<2)DIE("deg");if(d==0||d>=13)big=true;}
    if(big&&(c.c[YY].n||c.c[ZZ].n))DIE("Y,Z in unbounded cell");
    if(c.c[WW].n<=0)DIE("w");for(int j:{LL,MM,YY,ZZ})if(c.c[j].n<0)DIE("mult<0");
    for(Q p:{c.plo,c.phi})for(Q mm:{c.mlo,c.mhi}){N P=C(p),MMm;/* m may need denominators 14 */ Q k=sub(c.c[K0],mq(Q{-1,1},mq(c.c[K1],p)));if(k.n<0||!le(k,c.c[WW]))DIE("k range");
      Q r=sub(c.c[R0],mq(Q{-1,1},mq(c.c[R1],p)));if(r.n<0)DIE("r<0");
      for(int o:{L0,Q0}){Q v=sub(sub(c.c[o],mq(Q{-1,1},mq(c.c[o+1],p))),mq(Q{-1,1},mq(c.c[o+2],mm)));if(v.n<0){printf("cell %d %s = %lld/%lld\n",i,o==L0?"l":"q",v.n,v.d);DIE("l/q<0");}}}
    cells.push_back(c);}
  printf("%d cells, multiplier signs ok\n",nc);coverage(0,two_);
  set<pair<pair<int,int>,pair<int,int>>> need;vector<pair<int,int>> st;for(int i=0;i<nc;i++)for(int d:cells[i].deg)st.push_back({i,d});
  for(size_t i=0;i<st.size();i++)for(size_t j=i;j<st.size();j++)need.insert({min(st[i],st[j]),max(st[i],st[j])});
  size_t tot=need.size(),nr=0;
  for(int k=4;k<ac;k++){tf.open(av[k]);while(getline(tf,ln)){istringstream is(ln);string c;int i,d,j,e;if(!(is>>c>>i>>d>>j>>e)||c!="R")DIE("root");
      pair<int,int>A{i,d},Bb{j,e};if(!need.erase({min(A,Bb),max(A,Bb)}))DIE("unneeded/duplicate root");nr++;
      It box[5]={{toU(cells[i].plo),toU(cells[i].phi)},{toU(cells[i].mlo),toU(cells[i].mhi)},{toU(cells[j].plo),toU(cells[j].phi)},{toU(cells[j].mlo),toU(cells[j].mhi)},{toU(tl),toU(th)}};
      walk(cells[i],d,cells[j],e,box,0);}
    tf.close();tf.clear();printf("%s done: roots %zu leaves %lld maxdepth %d\n",av[k],nr,nleaf,maxdepth);fflush(stdout);}
  printf("roots required %zu missing %zu\n",tot,need.size());printf(need.empty()?"ACCEPT\n":"partial (roots missing)\n");}
