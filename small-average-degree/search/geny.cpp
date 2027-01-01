// Box certificates, Bernstein. usage: genc NAME.txt NAME.tree maxleaves [W1 W2]
// variables 0=c 1=mu 2=mv 3=t. Degrees (5|4, 3,3, 3|2).  doubles; not trusted.
#include <bits/stdc++.h>
using namespace std; typedef double R;
static R a=0.8,cl,ch,b,Dm,sr; static int nJ,NW,NC; static R Dl[64],th[16],w[16][64]; 
struct Cell{int hand,j,d1,d2;R m0,m1,k0,k1,l0,l1,r0,r1,z0,z1;}; static vector<Cell> C; static bool S;
static int NCc,NT; // nodes in c and t
static R rq(FILE*f){char s[128];if(fscanf(f,"%127s",s)!=1){puts("eof");exit(1);}string t(s);size_t k=t.find('/');return k==string::npos?atof(s):atof(t.substr(0,k).c_str())/atof(t.substr(k+1).c_str());}
static R T4[4][4],Tc[6][6],Tt[4][4]; // node values -> bernstein
static void mk(int D,R*T){int n=D+1;vector<vector<R>>A(n,vector<R>(2*n,0));for(int i=0;i<n;i++){R z=(R)i/D;for(int k=0;k<n;k++){R cb=1;for(int q=0;q<k;q++)cb=cb*(D-q)/(q+1);A[i][k]=cb*pow(z,k)*pow(1-z,D-k);}A[i][n+i]=1;}
 for(int i=0;i<n;i++){int p=i;for(int r=i;r<n;r++)if(fabs(A[r][i])>fabs(A[p][i]))p=r;swap(A[i],A[p]);R v=1/A[i][i];for(auto&x:A[i])x*=v;for(int r=0;r<n;r++)if(r!=i){R f=A[r][i];for(int k=0;k<2*n;k++)A[r][k]-=f*A[i][k];}}
 for(int i=0;i<n;i++)for(int k=0;k<n;k++)T[i*n+k]=A[i][n+k];}
// one side at (c node, m node)
struct Sd{R ze,D,mu,nu,p,G,A0,k,l,r,Vd,rm,rp;}; // A0=((1+1/d)g - a - k m/d - K V/d)
struct Box{R l[4],h[4];int dep;R zu,zv;};
static const int KC=6,MXN=6*4*4*4; struct Arr{int N;R f[MXN],C[KC][MXN];};
static void side(Sd o[6][4],const Cell&q,int d,R c0,R c1,R m0,R m1,R Kuu,int jv){R x=1.0/d;for(int i=0;i<NCc;i++){R c=c0+(c1-c0)*i/(NCc-1),p=q.j-c;for(int e=0;e<4;e++){R m=m0+(m1-m0)*e/3;Sd&s=o[i][e];bool pos=q.j>=ch-1e-12;s.p=p;s.mu=pos?m+p:m;s.nu=pos?m:m-p;s.D=pos?s.mu:s.nu;s.G=s.mu-b*p;R g=s.G+(q.j-d)*Dl[q.j];s.k=q.k0+q.k1*m;s.l=q.l0+q.l1*m;s.r=pos?0:q.r0+q.r1*m;s.ze=q.z0+q.z1*m;s.A0=(1+x)*g-a-s.k*m*x-Kuu*s.mu*p*(s.mu+s.nu)*x-(d-1)*Dl[jv];s.rm=s.r*m;s.rp=-s.r*p;}}}
static R KK(int i,int j){R z=0;for(int g=0;g<NW;g++)z+=th[g]*w[g][i]*w[g][j];return z;}
static void tens(R*f){ // f[c][mu][mv][t]
 static thread_local R g[MXN];int n0=NCc,n3=NT;
 for(int i=0;i<n0*16;i++){R*q=f+i*n3,z[4];for(int k=0;k<n3;k++){z[k]=0;for(int e=0;e<n3;e++)z[k]+=Tt[0][k*n3+e]*q[e];}for(int k=0;k<n3;k++)q[k]=z[k];}
 for(int i=0;i<n0*4;i++)for(int t=0;t<n3;t++){R*q=f+i*4*n3+t,z[4];for(int k=0;k<4;k++){z[k]=0;for(int e=0;e<4;e++)z[k]+=T4[k][e]*q[e*n3];}for(int k=0;k<4;k++)q[k*n3]=z[k];}
 for(int i=0;i<n0;i++)for(int t=0;t<4*n3;t++){R*q=f+i*16*n3+t,z[4];for(int k=0;k<4;k++){z[k]=0;for(int e=0;e<4;e++)z[k]+=T4[k][e]*q[e*4*n3];}for(int k=0;k<4;k++)q[k*4*n3]=z[k];}
 for(int t=0;t<16*n3;t++){R z[6];for(int k=0;k<n0;k++){z[k]=0;for(int e=0;e<n0;e++)z[k]+=Tc[0][k*n0+e]*f[e*16*n3+t];}for(int k=0;k<n0;k++)f[k*16*n3+t]=z[k];}(void)g;}
static void build(Arr&A,const Box&B,int i,int di,int j,int dj,R zu,R zv){static Sd U[6][4],V[6][4];const Cell&cu=C[i],&cv=C[j];R Ku=KK(cu.j,cu.j),Kv=KK(cv.j,cv.j),Kuv=KK(cu.j,cv.j);side(U,cu,di,B.l[0],B.h[0],B.l[1],B.h[1],Ku,cv.j);side(V,cv,dj,B.l[0],B.h[0],B.l[2],B.h[2],Kv,cu.j);
 R x=1.0/di,y=1.0/dj;int q=0;A.N=NCc*16*NT;R Bu=a+cu.d2*Dm-(cu.j-cu.d2)*Dl[cu.j],Bv=a+cv.d2*Dm-(cv.j-cv.d2)*Dl[cv.j];
 for(int e=0;e<NCc;e++)for(int m=0;m<4;m++)for(int n=0;n<4;n++){Sd&u=U[e][m],&v=V[e][n];R DD=u.D*v.D;
  R c0=(u.A0+v.A0)*DD-u.l*u.D*v.D*(v.nu+v.p*x)-v.l*DD*(u.nu+u.p*y)-u.rm*DD*(v.nu+v.p*x)-v.rm*DD*(u.nu+u.p*y)-u.rp*sr*sr*v.D-v.rp*sr*sr*u.D;
  c0-=DD*(u.ze*(u.mu+zu*zu*(v.nu+v.p*x))+v.ze*(v.mu+zv*zv*(u.nu+u.p*y)));
  R cT=u.k*v.D+v.k*u.D-DD*(Ku*u.nu+Kv*v.nu),c2=(u.l+u.rm)*v.D+(v.l+v.rm)*u.D,c4=2*sr*(u.rp*v.D+v.rp*u.D)+2*DD*(u.ze*zu+v.ze*zv),c3=2*Kuv*DD;R mm=u.mu*v.mu,nn=u.nu*v.nu;
  for(int k=0;k<NT;k++,q++){R t=B.l[3]+(B.h[3]-B.l[3])*k/(NT-1);A.f[q]=c0+t*(c4+cT*(1-t)+t*(c2+c3*t));A.C[0][q]=mm-t*t;A.C[1][q]=nn-(1-t)*(1-t);A.C[2][q]=Bu-u.G;A.C[3][q]=Bv-v.G;A.C[4][q]=DD*A.C[0][q];A.C[5][q]=DD*A.C[1][q];}}
 tens(A.f);for(int k=0;k<KC;k++)tens(A.C[k]);}
static const R YM=8192;
static R lp(const Arr&A,R*y){const int N=KC+1,M=A.N;int B[N];R BI[N][N];memset(BI,0,sizeof BI);int j0=0;R best=1e300;for(int j=0;j<M;j++)if(A.f[j]<best){best=A.f[j];j0=j;}
 B[0]=j0;BI[0][0]=1;for(int i=0;i<KC;i++){R cc=A.C[i][j0];if(cc<0){B[i+1]=M+i;BI[i+1][i+1]=1;BI[i+1][0]=-cc;}else{B[i+1]=M+KC+i;BI[i+1][i+1]=-1;BI[i+1][0]=cc;}}
 auto cost=[&](int j){return j<M?A.f[j]:(j<M+KC?YM:0.0);};static R red[MXN];
 for(int it=0;it<200;it++){R pi[N];for(int k=0;k<N;k++){pi[k]=0;for(int i=0;i<N;i++)pi[k]+=cost(B[i])*BI[i][k];}
  for(int i=0;i<KC;i++)y[i]=pi[i+1];int e=-1;R mr=-1e-11;for(int j=0;j<M;j++)red[j]=A.f[j]-pi[0];for(int i=0;i<KC;i++){R z=pi[i+1];if(z!=0)for(int j=0;j<M;j++)red[j]-=z*A.C[i][j];}for(int j=0;j<M;j++)if(red[j]<mr){mr=red[j];e=j;}
  for(int i=0;i<KC;i++){R r=YM-pi[i+1];if(r<mr){mr=r;e=M+i;}r=pi[i+1];if(r<mr){mr=r;e=M+KC+i;}}
  if(e<0)break;
  R col[N];for(int i=0;i<N;i++)col[i]=0;if(e<M){col[0]=1;for(int i=0;i<KC;i++)col[i+1]=A.C[i][e];}else if(e<M+KC)col[e-M+1]=1;else col[e-M-KC+1]=-1;
  R d[N];int lv=-1;R t=1e300;for(int i=0;i<N;i++){d[i]=0;for(int k=0;k<N;k++)d[i]+=BI[i][k]*col[k];}
  for(int i=0;i<N;i++)if(d[i]>1e-11){R r=max(BI[i][0],0.0)/d[i];if(r<t-1e-14||(r<=t+1e-14&&lv>=0&&d[i]>d[lv])){t=r;lv=i;}}
  if(lv<0)break;R pv=1/d[lv];for(int k=0;k<N;k++)BI[lv][k]*=pv;for(int i=0;i<N;i++)if(i!=lv)for(int k=0;k<N;k++)BI[i][k]-=d[i]*BI[lv][k];B[lv]=e;}
 for(int i=0;i<KC;i++)y[i]=min(YM,max(0.0,y[i]));R m=1e300;for(int j=0;j<M;j++){R r=A.f[j];for(int i=0;i<KC;i++)r-=y[i]*A.C[i][j];m=min(m,r);}return m;}
static long nev=0;
struct Leaf{R zu,zv,y[4][KC];int nc;R val;};
static int combos(int i,int j,int cc[4][2]){int n=0;int a1[2]={C[i].d2,C[i].d1},a2[2]={C[j].d2,C[j].d1};for(int p=0;p<(a1[0]==a1[1]?1:2);p++)for(int q=0;q<(a2[0]==a2[1]?1:2);q++){cc[n][0]=a1[p];cc[n][1]=a2[q];n++;}return n;}
static R ev(const Box&B,int i,int j,Leaf&L,bool rd){int cc[4][2];L.nc=combos(i,j,cc);R w=1e300;static Arr A;for(int k=0;k<L.nc;k++){nev++;build(A,B,i,cc[k][0],j,cc[k][1],L.zu,L.zv);R*y=L.y[k];R z=lp(A,y);
  if(rd&&z>-1e-9){R best=-1;R yr[KC],yb[KC];for(R sc:{4.,16.,64.,256.,4096.}){R m=1e300;for(int q=0;q<KC;q++)yr[q]=floor(y[q]*sc+.5)/sc;for(int q=0;q<A.N;q++){R r=A.f[q];for(int e=0;e<KC;e++)r-=yr[e]*A.C[e][q];m=min(m,r);}if(m>1e-11){best=m;memcpy(yb,yr,sizeof yr);break;}}if(best>0){memcpy(y,yb,sizeof yb);z=best;}else z=min(z,-1e-12);}
  else if(rd)z=min(z,-1e-12);
  w=min(w,z);if(rd&&w<=0)break;}
 L.val=w;return w;}
static R zopt(const Box&B,int i,int j,bool first,R f){ // for zeta of first end: z=t/(nu_v+p_v/d)
 const Cell&u=first?C[i]:C[j],&v=first?C[j]:C[i];R c=.5*(B.l[0]+B.h[0]),mu_=.5*(B.l[first?1:2]+B.h[first?1:2]),mv=.5*(B.l[first?2:1]+B.h[first?2:1]);if(u.z0+u.z1*mu_<=0&&u.z0==0&&u.z1==0)return 0;
 R pu=u.j-c,pv=v.j-c,Mu=mu_+max(pu,0.),Nu=mu_+max(-pu,0.),Mv=mv+max(pv,0.),Nv=mv+max(-pv,0.);R s1=sqrt(Mu*Mv),s2=sqrt(Nu*Nv);R lo=max(B.l[3],max(-s1,1-s2)),hi=min(B.h[3],min(s1,1+s2));R t=lo<=hi?.5*(lo+hi):(B.l[3]+B.h[3])/2;if(t<=0)return 0;
 R x=.35/u.d1+.65/u.d2,de=Nv+pv*x;R z=de>t/16?t/de:16;return floor(z*f*64+.5)/64;}
static R r64(R x){return floor(min(max(x,0.0),40.0)*64+.5)/64;}
static R evalb(const Box&B,int i,int j,Leaf&L,bool rd){R a1=zopt(B,i,j,true,1),a2=zopt(B,i,j,false,1);bool hu=C[i].z0!=0||C[i].z1!=0,hv=C[j].z0!=0||C[j].z1!=0;L.zu=a1;L.zv=a2;R z=ev(B,i,j,L,rd);if(!hu&&!hv)return z;if(rd&&z>0)return z;
 auto tr=[&](R p,R q){Leaf M;M.zu=hu?r64(p):0;M.zv=hv?r64(q):0;R w=ev(B,i,j,M,rd);if(w>z){z=w;L=M;}return z;};
 if(B.zu>=0){tr(B.zu,B.zv);if(rd&&z>0)return z;}
 if(rd){ // local search on unrounded value
  Leaf M=L;R zz=ev(B,i,j,M,false);R st=.2;for(int it=0;it<5&&zz<=1e-9;it++){bool imp=false;for(int k=0;k<4&&zz<=1e-9;k++){if((k<2&&!hu)||(k>=2&&!hv))continue;Leaf Q;Q.zu=M.zu;Q.zv=M.zv;R f=(k&1)?1/(1+st):1+st;(k<2?Q.zu:Q.zv)=r64((k<2?Q.zu:Q.zv)*f+((k&1)?0:.016));R w=ev(B,i,j,Q,false);if(w>zz){zz=w;M=Q;imp=true;}}if(!imp)st*=.4;}
  tr(M.zu,M.zv);L.zu=M.zu;L.zv=M.zv;if(z<=0)z=zz>0?-1e-12:zz;}
 return z;}
int main(int ac,char**av){FILE*f=fopen(av[1],"r");cl=rq(f);ch=rq(f);b=rq(f);Dm=rq(f);sr=rq(f);nJ=(int)rq(f);vector<int>Js;for(int i=0;i<nJ;i++){int j=(int)rq(f);Js.push_back(j);Dl[j]=rq(f);}NW=(int)rq(f);for(int g=0;g<NW;g++){th[g]=rq(f);for(int j:Js)w[g][j]=rq(f);}NC=(int)rq(f);
 for(int i=0;i<NC;i++){Cell q;q.hand=(int)rq(f);q.j=(int)rq(f);q.d1=(int)rq(f);q.d2=(int)rq(f);q.m0=rq(f);q.m1=rq(f);q.k0=rq(f);q.k1=rq(f);q.l0=rq(f);q.l1=rq(f);q.r0=rq(f);q.r1=rq(f);q.z0=rq(f);q.z1=rq(f);C.push_back(q);}fclose(f);
 S=true;NCc=6;NT=4;mk(3,T4[0]);mk(5,Tc[0]);mk(3,Tt[0]);
 FILE*o=fopen(av[2],"w");long ML=atol(av[3]);R W1=ac>4?atof(av[4]):1,W2=ac>5?atof(av[5]):.1;int MD=ac>6?atoi(av[6]):40;long tot=0,tests=0,nr=0;bool ok=true;R mm=1e9;
 int nf=0;for(int i=0;i<NC&&nf<60;i++)for(int j=i;j<NC&&nf<60;j++){if(C[i].hand&&C[j].hand)continue;nr++;Box B;B.dep=0;B.zu=B.zv=-1;B.l[0]=cl;B.h[0]=ch;B.l[1]=C[i].m0;B.h[1]=C[i].m1;B.l[2]=C[j].m0;B.h[2]=C[j].m1;B.l[3]=-1;B.h[3]=2;Box RB=B;
  fprintf(o,"R %d %d\n",i,j);vector<Box>s{B};long lf=0;bool fail=false;int md=0;
  while(!s.empty()){B=s.back();s.pop_back();Leaf L;R z=evalb(B,i,j,L,true);if(z>0){lf++;tests+=L.nc;mm=min(mm,z);md=max(md,B.dep);fprintf(o,"L %ld %ld",(long)(L.zu*64+.5),(long)(L.zv*64+.5));for(int q=0;q<L.nc;q++)for(int k=0;k<KC;k++)fprintf(o," %ld",(long)(L.y[q][k]*4096+.5));fprintf(o,"\n");continue;}
   if(B.dep>MD||tot+lf>ML){fail=true;break;}
   B.zu=L.zu;B.zv=L.zv;z=ev(B,i,j,L,false);
   int wk=0;R bs=-1e300;Box X[4],Y[4];for(int k=0;k<4;k++){X[k]=Y[k]=B;R m2=.5*(B.l[k]+B.h[k]);X[k].h[k]=m2;Y[k].l[k]=m2;X[k].dep=Y[k].dep=B.dep+1;if(!(B.h[k]>B.l[k]))continue;Leaf q;R z1=min(evalb(X[k],i,j,q,false),0.0),z2=min(evalb(Y[k],i,j,q,false),0.0);R sc=min(z1,z2)+W1*max(z1,z2)+W2*(1e-5-z)*(B.h[k]-B.l[k])/(RB.h[k]-RB.l[k]);if(sc>bs){bs=sc;wk=k;}}
   if(getenv("DBG")&&B.dep>25){printf("dep %d z %.3g zu %g zv %g |",B.dep,z,L.zu,L.zv);for(int k=0;k<4;k++){Leaf q;R a1=evalb(X[k],i,j,q,false);R u1=q.zu,v1=q.zv;R a2=evalb(Y[k],i,j,q,false);printf(" %d: %.3g(%g,%g) %.3g(%g,%g)",k,a1,u1,v1,a2,q.zu,q.zv);}printf(" ->%d c%g mu %g..%g mv %g..%g t %g..%g\n",wk,B.l[0],B.l[1],B.h[1],B.l[2],B.h[2],B.l[3],B.h[3]);}
   fprintf(o,"S %d\n",wk);s.push_back(Y[wk]);s.push_back(X[wk]);}
  tot+=lf;if(fail){int cc[4][2];int n=combos(i,j,cc);R wv=1e300;int wq=0;static Arr A;for(int q=0;q<n;q++){R y[KC];build(A,B,i,cc[q][0],j,cc[q][1],zopt(B,i,j,true,1),zopt(B,i,j,false,1));R v=lp(A,y);if(v<wv){wv=v;wq=q;}}
   printf("(%d j%d d%d)-(%d j%d d%d) leaves %ld depth %d FAIL\n",i,C[i].j,cc[wq][0],j,C[j].j,cc[wq][1],lf,B.dep);printf("  at c %.9g..%.9g mu %.9g..%.9g mv %.9g..%.9g t %.9g..%.9g\n",B.l[0],B.h[0],B.l[1],B.h[1],B.l[2],B.h[2],B.l[3],B.h[3]);ok=false;nf++;if(tot>ML)nf=1000;}}
 fclose(o);printf("%s roots %ld leaves %ld tests %ld evals %ld min %g %s\n",av[1],nr,tot,tests,nev,mm,ok?"OK":"FAILED");return !ok;}
