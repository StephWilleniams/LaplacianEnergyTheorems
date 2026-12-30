// REVIEW8: independent rigorous check of (EI), written from MC.md only.
// All arithmetic: doubles, FE_UPWARD, interval = (-lo, hi). t is eliminated exactly (quadratic); subdivision in (q_u,m_u,q_v,m_v[,t]), q=|p|.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <algorithm>
#include <vector>
using namespace std;
struct I{double n,h; double lo()const{return -n;}};           // [-n,h]
static inline I mk(double l,double h){return{-l,h};}
static inline I pt(double x){return{-x,x};}
static inline I operator+(I a,I b){return{a.n+b.n,a.h+b.h};}
static inline I operator-(I a){return{a.h,a.n};}
static inline I operator-(I a,I b){return{a.n+b.h,a.h+b.n};}
static inline I operator*(I a,I b){
  double al=-a.n,bl=-b.n;
  double h=max(max(a.n*b.n,al*b.h),max(a.h*bl,a.h*b.h));      // (-al)(-bl)=al*bl
  double n=max(max(a.n*bl,a.n*b.h),max(a.h*b.n,(-a.h)*b.h));
  return{n,h};}
static inline I inv(I a){ // a>0
  return{(-1.0)/a.h, 1.0/(-a.n)};}
static inline I sq(I a){double l=-a.n; if(l>=0)return{(a.n)*l,a.h*a.h}; if(a.h<=0)return{a.h*(-a.h),a.n*a.n}; return{0.0,max(a.n*a.n,a.h*a.h)};}
static I rat(double p,double q){return{(-p)/q,p/q};}
int c;I ca,cb,cg[2],th,A0,B0,invd[40];
struct Fam{int du,dv,su,sv;bool lz[2];bool hand4a;}; // s: 0 '+',1 '-'; lz: lambda identically 0 on this piece
struct Box{double l[5],h[5];double y1,y2;int dep;};
struct Vx{I q,m,p,mu,nu,D,iD,k,lam,dl,G;};
static bool vert(Vx&w,I q,I m,int s,bool lz){
  w.q=q;w.m=m;w.D=q+m; if(w.D.n>=-1e-3)return false; w.iD=inv(w.D);
  if(s==0){w.p=q;w.mu=w.D;w.nu=m;}else{w.p=-q;w.mu=m;w.nu=w.D;}
  w.k=inv(pt(1)+th*m); w.G=m+cg[s]*q;
  if(lz){w.lam=pt(0);w.dl=pt(0);}
  else{I z=A0+B0*w.p; I d=s?-B0:B0;
    if(z.n<=0){w.lam=z;w.dl=d;}                                  // z>=0
    else if(z.h<=0){w.lam=pt(0);w.dl=pt(0);}
    else{w.lam={0.0,z.h};w.dl={max(d.n,0.0),max(d.h,0.0)};}}
  return true;}
// lower bound of F over box x T; g = max abs gradients*radius for splitting; NAN if undefined
static double bound(const Fam&f,const Box&B,const I&T,double y1,double y2,double*loss){
  Vx u,v; 
  if(!vert(u,mk(B.l[0],B.h[0]),mk(B.l[1],B.h[1]),f.su,f.lz[0]))return -1e300;
  if(!vert(v,mk(B.l[2],B.h[2]),mk(B.l[3],B.h[3]),f.sv,f.lz[1]))return -1e300;
  I Y1=pt(y1),Y2=pt(y2),one=pt(1),iu=invd[f.du],iv=invd[f.dv];
  I tt=T*(one-T); // refine: t(1-t)=1/4-(t-1/2)^2
  {I z=mk(0.25,0.25)-sq(T-pt(0.5)); tt={min(tt.n,z.n),min(tt.h,z.h)};}
  I t2=sq(T);
  I g[4];
  auto grads=[&](const Vx&u,const Vx&v,int su,I iu,I iv,I&gq,I&gm){
    I iD2=sq(u.iD);
    gm=(one+iu)-sq(u.k)*iu-v.lam-tt*(th*sq(u.k)*u.iD+u.k*iD2)-t2*u.lam*iD2-Y1*v.mu-Y2*v.nu;
    gq=cg[su]*(one+iu)-u.dl*(v.nu+v.p*iu)-tt*u.k*iD2+t2*(u.dl*u.iD-u.lam*iD2);
    if(su==0)gq=gq-v.lam*iv-Y1*v.mu; else gq=gq-v.lam*(one-iv)-Y2*v.nu;};
  grads(u,v,f.su,iu,iv,g[0],g[1]); grads(v,u,f.sv,iv,iu,g[2],g[3]);
  double x0[4],L=0;
  for(int i=0;i<4;i++){
    double w=B.h[i]-B.l[i];
    if(g[i].n<=0){x0[i]=B.l[i];loss[i]=w*(g[i].h+g[i].n)*0.5;}
    else if(g[i].h<=0){x0[i]=B.h[i];loss[i]=w*(g[i].h+g[i].n)*0.5;}
    else{double c0=B.l[i]+0.5*w; if(c0>B.h[i])c0=B.h[i]; x0[i]=c0;
      double r=max(B.h[i]-c0,c0-B.l[i]); double e=r*max(g[i].n,g[i].h); L+=e;loss[i]=2*e;}
  }
  vert(u,pt(x0[0]),pt(x0[1]),f.su,f.lz[0]);vert(v,pt(x0[2]),pt(x0[3]),f.sv,f.lz[1]);
  I K=u.k*u.iD+v.k*v.iD, La=u.lam*u.iD+v.lam*v.iD;
  I C=u.G*(one+iu)+v.G*(one+iv)-ca-ca-u.k*u.m*iu-v.k*v.m*iv-u.lam*(v.nu+v.p*iu)-v.lam*(u.nu+u.p*iv)-Y1*u.mu*v.mu-Y2*u.nu*v.nu+Y2;
  I al=La-K+Y1+Y2, be=K-Y2-Y2;
  double tc=0.5*(T.h-T.n); double r=max(T.h-tc,tc+T.n); I tC=pt(tc);
  I f0=C+tC*(be+al*tC); I sl=be+(al+al)*tC; double Bm=max(sl.n,sl.h); double all=-al.n; // alpha lower
  double drop; // upper bound on -(min over |s|<=r of -Bm|s|+all s^2)
  if(all>0&&Bm<2*all*r){ double den=-((-4.0)*all); drop=(Bm*Bm)/den; }
  else drop=max(0.0,Bm*r+(-all*r)*r);
  loss[4]=drop*0.0+ (T.h+T.n);
  return -(f0.n+L+drop);
}
FILE*df=0;
long nB=0,nI=0,nH=0;double minb=1e9;int maxdep=0;
static bool prove(const Fam&f,Box B){
  vector<Box> st;st.push_back(B);
  I a=ca; double r6=-((-3.0)/50.0); // <= 3/50 ? computed below exactly as lower bound
  r6=-(rat(3,50).n);
  while(!st.empty()){
    B=st.back();st.pop_back(); if(B.dep>maxdep)maxdep=B.dep; if(B.dep>120){printf("FAIL depth du=%d dv=%d s=%d%d q,m=(%g..%g %g..%g)(%g..%g %g..%g) t %g..%g\n",f.du,f.dv,f.su,f.sv,B.l[0],B.h[0],B.l[1],B.h[1],B.l[2],B.h[2],B.l[3],B.h[3],B.l[4],B.h[4]);return false;}
    I qu=mk(B.l[0],B.h[0]),mu=mk(B.l[1],B.h[1]),qv=mk(B.l[2],B.h[2]),mv=mk(B.l[3],B.h[3]);
    I Gu=mu+cg[f.su]*qu,Gv=mv+cg[f.sv]*qv;
    if(-Gu.n>=a.h||-Gv.n>=a.h){nI++;if(df)fprintf(df,"I\n");continue;}
    double Muh=f.su?mu.h:mu.h+qu.h,Nuh=f.su?mu.h+qu.h:mu.h,Mvh=f.sv?mv.h:mv.h+qv.h,Nvh=f.sv?mv.h+qv.h:mv.h;
    double s=sqrt(Muh*Mvh),q=sqrt(Nuh*Nvh);           // upper bounds
    double tl=max(max(-s,-(q-1.0)),B.l[4]),thh=min(min(s,1.0+q),B.h[4]);
    if(f.hand4a){ // both p<=0, lam=0, d<=c-1: t<=0 done by (4a)
      tl=max(tl,0.0);
      if(f.du==c-1&&f.dv==c-1&&mu.h<=r6&&mv.h<=r6){nH++;if(df)fprintf(df,"H\n");continue;} }
    if(tl>thh){nI++;if(df)fprintf(df,"I\n");continue;}
    I T=mk(tl,thh);double loss[5]={0};
    // multipliers from centre (any y>=0 is legitimate)
    double best=-1e300,y1=B.y1,y2=B.y2; double bl[5]={0};
    auto tr=[&](double a1,double a2){if(!(a1>=0&&a2>=0&&a1<1e6&&a2<1e6))return false;double L[5];double z=bound(f,B,T,a1,a2,L);if(z>best){best=z;y1=a1;y2=a2;copy(L,L+5,bl);return true;}return false;};
    tr(B.y1,B.y2); if(best<0)tr(0,0); if(best<0){tr(1,0);tr(0,1);tr(1,1);
      double sg=0.5;
      for(int it=0;it<14&&best<0;it++){bool ok=false;
        ok|=tr(y1+sg,y2); if(best>=0)break; ok|=tr(max(0.,y1-sg),y2);if(best>=0)break; ok|=tr(y1,y2+sg);if(best>=0)break; ok|=tr(y1,max(0.,y2-sg));if(best>=0)break;
        ok|=tr(y1+sg,max(0.,y2-sg));if(best>=0)break;ok|=tr(max(0.,y1-sg),y2+sg);if(best>=0)break;ok|=tr(y1+sg,y2+sg);
        if(!ok)sg*=0.45; if(sg<0.01)break;}}
    if(best>=0){nB++;if(best<minb)minb=best;if(df)fprintf(df,"B %a %a\n",y1,y2);continue;}
    // split
    int k=0;double w=-1;
    if(best<-1e299){for(int i=0;i<4;i++)if(B.h[i]-B.l[i]>w){w=B.h[i]-B.l[i];k=i;}}
    else{ for(int i=0;i<4;i++){double z=bl[i]+0.02*(B.h[i]-B.l[i]);if(z>w){w=z;k=i;}}
      double mx=0;for(int i=0;i<4;i++)mx=max(mx,B.h[i]-B.l[i]); if(thh-tl>3*mx){k=4;} }
    Box X=B,Y=B;X.dep=Y.dep=B.dep+1;X.y1=Y.y1=y1;X.y2=Y.y2=y2;
    X.l[4]=Y.l[4]=tl;X.h[4]=Y.h[4]=thh;
    double md=X.l[k]+0.5*(X.h[k]-X.l[k]); if(md>X.h[k])md=X.h[k]; X.h[k]=md;Y.l[k]=md;if(df)fprintf(df,"S %d %a\n",k,md); st.push_back(X);st.push_back(Y);
  }
  return true;}
int main(int n,char**v){
  c=atoi(v[1]); fesetround(FE_UPWARD); volatile double one=1;
  ca=rat(2.0*c*one,3.0*c-2);cb=rat(2.0*(c-1)*one,3.0*c-2);cg[0]=pt(1)-cb;cg[1]=cb;
  if(c==4){th=rat(7*one,10);A0=rat(1*one,5);B0=rat(6*one,25);}else{th=rat(3*one,5);A0=rat(19*one,100);B0=rat(23*one,100);}
  if(n>2)df=fopen(v[2],"w"); 
  for(int d=1;d<40;d++)invd[d]=rat(one,d);
  // kink: q0=A0/B0 upper; for c=4 5/6, else 19/23
  double q0=c==4?rat(5*one,6).h:rat(19*one,23).h;
  double qmax=rat(c*one,c-1).h, ah=ca.h, r6=rat(3*one,50).lo();
  bool all=true;
  for(int du=2;du<=c+1;du++)for(int dv=du;dv<=c+1;dv++){
    struct P{int s;double l,h;bool lz;};vector<P>pu,pv;
    for(int e=0;e<2;e++){int d=e?dv:du;auto&P_=e?pv:pu;
      P_.push_back({0,(double)max(0,d-c),2.0,false});
      if(d<=c-1){double top=min(qmax,(double)(c-d)); P_.push_back({1,0.0,min(q0,top),false}); if(top>q0)P_.push_back({1,q0,top,true});}}
    long b0=nB,i0=nI;bool ok=true;
    for(auto&x:pu)for(auto&y:pv){
      Fam f{du,dv,x.s,y.s,{x.lz,y.lz},x.lz&&y.lz};
      vector<pair<double,double>> ms={{0.0,ah}}; if(f.hand4a&&du==c-1&&dv==c-1)ms={{0.0,r6},{r6,ah}};
      for(auto&A:ms)for(auto&C:ms){Box B{{x.l,A.first,y.l,C.first,-4},{x.h,A.second,y.h,C.second,4},0,0,0};if(df){fprintf(df,"R %d %d %d %d %d %d",du,dv,x.s,y.s,(int)x.lz,(int)y.lz);for(int i=0;i<4;i++)fprintf(df," %a %a",B.l[i],B.h[i]);fprintf(df,"\n");}ok&=prove(f,B);}
    }
    all&=ok; printf("c=%d (%d,%d) %s B=%ld I=%ld\n",c,du,dv,ok?"proved":"FAILED",nB-b0,nI-i0);fflush(stdout);
  }
  printf("c=%d RESULT %s: B %ld, infeasible %ld, hand %ld, min bound %.3e, depth %d\n",c,all?"ALL PROVED":"FAILED",nB,nI,nH,minb,maxdep);
}
