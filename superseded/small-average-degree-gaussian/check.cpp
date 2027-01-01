// Independent checker for (EI), both slice kinds, written from PROOF.md sections 2-5.
// Directed rounding: MXCSR/x87 set upward; an interval is (n,h) = (-lo, hi), every bound is computed as an upper bound.
// g++ -O2 -frounding-math -ffp-contract=off
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <fstream>
#include <sstream>
#include <iostream>
#include <map>
#include <set>
using namespace std;
typedef long long ll;
static const double INF=HUGE_VAL;
struct iv{double n,h; double lo()const{return -n;} };
static inline iv mk(double l,double h){return iv{-l,h};}
static inline iv pt(double x){return iv{-x,x};}
static inline iv operator+(iv a,iv b){return iv{a.n+b.n,a.h+b.h};}
static inline iv operator-(iv a){return iv{a.h,a.n};}
static inline iv operator-(iv a,iv b){return iv{a.n+b.h,a.h+b.n};}
static inline iv operator*(iv a,iv b){ // a in [-an,ah]
  double al=-a.n,bl=-b.n;
  double h=max(max(al*bl,a.h*b.h),max(al*b.h,a.h*bl));
  double n=max(max(a.n*bl,(-a.h)*b.h),max(a.n*b.h,(-a.h)*bl));
  return iv{n,h};}
static inline iv inv(iv a){ if(a.n<0) return iv{(-1.0)/a.h,1.0/(-a.n)}; if(a.h<0) return iv{(-1.0)/a.h,1.0/(-a.n)}; fprintf(stderr,"inv0\n"); exit(3);}
static inline iv operator/(iv a,iv b){return a*inv(b);}
static inline iv isqrt(iv a){ if(a.n>0){fprintf(stderr,"sqrt\n");exit(3);} double l=-a.n; double s=sqrt(l); // s>=true; go down
  double d=nextafter(s,0.0); if(l==0) d=0; return iv{-d,sqrt(a.h)};}
static inline iv sq(iv a){ iv r=a*a; if(r.n>0) r.n=0; return r;}
static inline iv hull(iv a,iv b){return iv{max(a.n,b.n),max(a.h,b.h)};}
static inline iv scale(double s,iv a){return pt(s)*a;}
static inline double mid(iv a){return 0.5*(a.h-a.n);}
static iv dec(const string&s){ // decimal string -> enclosing interval
  double x=strtod(s.c_str(),0); return mk(nextafter(x,-INF),nextafter(x,INF));}
static iv over1e4(ll k){return pt((double)k)/pt(10000.0);}
// AD in (mu,mv,t,c)
struct ad{iv v; iv g[4];};
static inline ad K(iv x){ad r;r.v=x;for(int i=0;i<4;i++)r.g[i]=pt(0);return r;}
static inline ad K(double x){return K(pt(x));}
static inline ad operator+(const ad&a,const ad&b){ad r;r.v=a.v+b.v;for(int i=0;i<4;i++)r.g[i]=a.g[i]+b.g[i];return r;}
static inline ad operator-(const ad&a,const ad&b){ad r;r.v=a.v-b.v;for(int i=0;i<4;i++)r.g[i]=a.g[i]-b.g[i];return r;}
static inline ad operator-(const ad&a){ad r;r.v=-a.v;for(int i=0;i<4;i++)r.g[i]=-a.g[i];return r;}
static inline ad operator*(const ad&a,const ad&b){ad r;r.v=a.v*b.v;for(int i=0;i<4;i++)r.g[i]=a.g[i]*b.v+a.v*b.g[i];return r;}
static inline ad operator*(iv s,const ad&a){ad r;r.v=s*a.v;for(int i=0;i<4;i++)r.g[i]=s*a.g[i];return r;}
static inline ad chain(iv f,iv df,const ad&a){ad r;r.v=f;for(int i=0;i<4;i++)r.g[i]=df*a.g[i];return r;}
static inline ad ainv(const ad&a){iv q=inv(a.v);return chain(q,-(q*q),a);}
static inline ad asqrt(const ad&a){iv s=isqrt(a.v);return chain(s,inv(pt(2)*s),a);}
// F table
struct FR{double bl,bh,Fl,Fh,rl,rh;}; static vector<FR> FT; static vector<int> FI; static const double GH=1/256.;
static bool BADF;
static inline int findb(double b){ // largest k with FT[k].bh<=b, -1 if none
  if(b<FT[0].bh) return -1; if(b>=FT.back().bh) return FT.size()-1;
  int c=(int)floor(b/GH); if(c>=(int)FI.size())c=FI.size()-1; int k=FI[c]; while(k>0&&FT[k].bh>b)k--; while(k+1<(int)FT.size()&&FT[k+1].bh<=b)k++; return k;}
static inline double Flow(double b){ // lower bound of F(b), F increasing concave
  int k=findb(b); if(k<0){BADF=true;return -1e9;} const FR&p=FT[k]; if(k+1==(int)FT.size()) return p.Fl;
  const FR&q=FT[k+1]; if(b>q.bl) b=q.bl; // F(b) >= Fk + (b-bk)*(Fk+1-Fk)/(bk+1-bk) ; all factors rounded down, slope >=0
  double num=q.Fl-p.Fh; // rounded up; get down version
  double nd=-(p.Fh-q.Fl); if(nd<0) nd=0; (void)num;
  double den=q.bh-p.bl; double sl=-((-nd)/den); double db=-(p.bh-b); if(db<0)db=0;
  double add=-((-sl)*db); double r=-(-p.Fl-add); return r;}
static inline iv Fder(double bl,double bh){ // F' = r decreasing in b
  int k=findb(bl); if(k<0){BADF=true;return mk(0,1e9);} double hi=FT[k].rh;
  int m=findb(bh); double lo= (m+2<(int)FT.size())?FT[m+2].rl:0.0; if(m<0) lo=FT[0].rl; return mk(lo,hi);}
struct Ref{char ty; string key; iv lam; double cst; vector<iv> gam; vector<double> W; vector<iv> A;};
static vector<iv> X; static vector<Ref> R; static map<string,int> RI; static int NX;
static iv hx(istream&f){string a,b;f>>a>>b;return mk(strtod(a.c_str(),0),strtod(b.c_str(),0));}
static double h1(istream&f){string a;f>>a;return strtod(a.c_str(),0);}
static string rkey(char ty,const string&d,double rho,double n0){char b[80];snprintf(b,80,"%c %d %.6f %.6f",ty,atoi(d.c_str()),rho,n0);return b;}
static void load(){
  ifstream f("myF.txt"); int n; f>>n; FT.resize(n); for(auto&r:FT){r.bl=h1(f);r.bh=h1(f);r.Fl=h1(f);r.Fh=h1(f);r.rl=h1(f);r.rh=h1(f);}
  if(!f){puts("F table");exit(3);}
  for(int i=0;i+1<n;i++) if(!(FT[i].bh<FT[i+1].bl&&FT[i].Fl<=FT[i+1].Fh)){puts("F order");exit(3);}
  FI.assign((int)(13/GH),0); {int k=0; for(size_t c=0;c<FI.size();c++){while(k+1<n&&FT[k+1].bh<=c*GH)k++;FI[c]=k;}}
  ifstream g("myrefs.txt"); int m; g>>NX>>m; X.resize(NX); for(auto&x:X)x=hx(g);
  for(int i=0;i<m;i++){Ref r;string t,d,rh,n0;g>>t>>d>>rh>>n0;r.ty=t[0];r.key=rkey(r.ty,d,atof(rh.c_str()),atof(n0.c_str()));r.lam=hx(g);r.cst=h1(g);r.gam.resize(NX);for(auto&x:r.gam)x=hx(g);r.W.resize(NX);for(auto&w:r.W)w=h1(g);
    if(r.ty=='A'){iv s=isqrt(pt(1)-sq(r.lam));for(int k=0;k<NX;k++){r.A.push_back(s*X[k]+r.lam*r.gam[k]); if(r.A[k].lo()<=0){puts("A<=0");exit(3);}}
      // constant: cst - sum W gam^2/2, down
      double c=-r.cst; for(int k=0;k<NX;k++) c+= (r.W[k]*sq(r.gam[k]).h)*0.5; r.cst=-c; }
    else for(int k=0;k<NX;k++) if(r.W[k]!=0&&X[k].h< -1e-300&&X[k].lo()<-1e-9){puts("N node");exit(3);}
    if(RI.count(r.key)){puts("dup ref");exit(3);} RI[r.key]=R.size(); R.push_back(r);}
  if(!g){puts("refs");exit(3);}
}
struct Ent{int r; iv q;};
struct Cell{int j,dl,dh; string sml,smh; iv ml,mh,eps; string seps; iv k0,k1,z0,z1,r0,r1; vector<Ent> e; iv C; double lo,hi; ll qs; ll iz0,iz1,ir0,ir1,ik0,ik1;};
struct Th{int a,b;iv th;ll it;};
static bool HYB; static iv CL,CH,A_,B_,LAM; static vector<Cell> cells; static vector<Th> ths;
static string TK[8];
// ---- the star function f(rho,V)/ as AD. bs: chosen b for N refs (floats)
struct Bs{vector<double> b;};
static void chooseb(const Cell&u,double rho,double Vn,Bs&o){ o.b.clear();
  for(auto&e:u.e){const Ref&r=R[e.r]; if(r.ty!='N')continue; double g=sqrt((1+rho)/(1-rho)),k=(1-rho*rho)*Vn;
    for(int i=0;i<NX;i++){ if(r.W[i]==0){o.b.push_back(1);continue;} double x0=mid(X[i])*g; // F'(b)=k(b-x0)
      int lo=0,hi=FT.size()-1; while(hi-lo>1){int m=(lo+hi)/2; if(FT[m].rh>k*(FT[m].bh-x0))lo=m;else hi=m;} 
      double b=FT[lo].bh; // refine linearly
      double d0=FT[lo].rh-k*(FT[lo].bh-x0),d1=FT[hi].rh-k*(FT[hi].bh-x0); if(d0>0&&d1<0) b+= (FT[hi].bh-FT[lo].bh)*d0/(d0-d1); b-=x0; if(!(b>1e-3))b=(X[i].h>1e-3)?max(b,0.0):1e-3; if(b>12)b=12; o.b.push_back(b);} } }
static ad fstar(const Cell&u,const ad&rho,const ad&Vn,const Bs&bs){ // sum q f ; Vn=V_v/eps_v
  ad tot=K(0.0); size_t ib=0; iv one=pt(1);
  for(auto&e:u.e){const Ref&r=R[e.r];
    if(r.ty=='A'){ // tau=((1-rho)/(1+rho)+lam^2)^(-1/2), increasing
      auto tau=[&](double x){iv p=pt(x);return inv(isqrt((one-p)/(one+p)+sq(r.lam)));};
      iv t0=tau(-rho.v.n),t1=tau(rho.v.h); iv T=hull(t0,t1);
      double S=0; iv D=pt(0); // S = - lower bound
      for(int i=0;i<NX;i++){ if(r.W[i]==0)continue; iv b=r.A[i]*T; double Fl=Flow(-b.n); S+=r.W[i]*(-Fl); iv d=Fder(-b.n,b.h); D=D+pt(r.W[i])*(r.A[i]*d);}
      iv op=one+rho.v; iv dt=T*T*T/sq(op); iv val=mk(-S,0.0);
      tot=tot+e.q*chain(val,D*dt,rho);
    } else { // trial b_i = X_i g(rho)+del_i, del_i>=0 fixed on the box, g=sqrt((1+rho)/(1-rho)), g'=g/(1-rho^2)
      // f = sum W [F(X g+del) - del^2 (1-rho^2) Vn/2]
      auto gf=[&](double x){iv p=pt(x);return isqrt((one+p)/(one-p));};
      iv g=hull(gf(-rho.v.n),gf(rho.v.h)); iv gp=g/((one-rho.v)*(one+rho.v)); double S=0; iv D=pt(0),Q=pt(0);
      for(int i=0;i<NX;i++){double de=bs.b[ib++]; if(r.W[i]==0)continue; iv xi=X[i]; if(xi.n>0)xi.n=0; if(xi.h<0)xi.h=0; /* node 0 */ iv b=xi*g+pt(de); S+=r.W[i]*(-Flow(-b.n)); D=D+pt(r.W[i])*(xi*Fder(-b.n,b.h)); Q=Q+pt(r.W[i])*sq(pt(de));}
      ad F=chain(mk(-S,0.0),D*gp,rho); tot=tot+e.q*(F-(pt(0.5)*Q)*(Vn*(K(1.0)-rho*rho))); } }
  return tot;}
struct St{ad m,p,mu,nu,D,G,V,Vn,ka,ze,r; bool pos;};
static bool sgnp(int j,bool&pos){ if(pt(j).lo()>=CH.h){pos=true;return true;} if((double)j<=-CL.n){pos=false;return true;} return false;}
static ad lin(iv a,iv b,const Cell&c,const ad&m){ iv s=(b-a)/(c.mh-c.ml); ad r=s*(m-K(c.ml)); r.v=r.v+a; return r;}
static void state(const Cell&u,const ad&m,const ad&c,St&s,bool mult){ sgnp(u.j,s.pos); s.m=m; s.p=K((double)u.j)-c;
  if(s.pos){s.mu=m+s.p;s.nu=m;s.G=m+(pt(1)-B_)*s.p;s.D=s.mu;}else{s.mu=m;s.nu=m-s.p;s.G=m-B_*s.p;s.D=s.nu;}
  s.V=s.mu+K(u.eps); s.Vn=inv(u.eps)*s.V;
  if(mult){s.ka=lin(u.k0,u.k1,u,m);s.ze=lin(u.z0,u.z1,u,m);s.r=lin(u.r0,u.r1,u,m);} }
struct Ch{double zu,zv;Bs bu,bv;};
static inline bool inU(const Th&t,int j){return t.a<=j&&j<=t.b;}
struct Pieces{int nu_,nv_; ad cu[2],cv[2],C1,C2; };
// one side: part depending on 1/d (for the end points) plus common part
static void side(const Cell&u,const St&s,const Cell&v,const St&w,const ad&t,const ad&rho,double z,const Bs&bs,bool vact,ad*out,int&n){
  ad t1=t*(K(1.0)-t); ad com=K(0.0),ovd=K(0.0);
  if(!u.e.empty()&&vact) com=com+A_*fstar(u,rho,w.Vn,bs);
  iv Z=pt(z),Z2=sq(Z);
  if(HYB){ ad Di=ainv(s.D); com=com+s.G-K(A_); ovd=s.G+LAM*(s.G-K(A_))+K(A_*u.C);
    com=com+s.ka*(t1*Di); ovd=ovd-s.ka*s.m;
    com=com-s.ze*(s.mu-(pt(2)*Z)*t+Z2*w.nu); ovd=ovd-s.ze*(Z2*w.p);
    if(u.ir0||u.ir1){com=com-s.r*(w.nu-(t*t)*Di); ovd=ovd-s.r*w.p;}
  } else { ovd=s.mu-K(A_)-B_*s.p+K(A_*u.C)+s.ka*(s.mu*s.nu); com=com-s.ka*t1;
    ovd=ovd-s.ze*(s.mu-(pt(2)*Z)*t+Z2*w.nu); // (zeta/d)[mu-2zt+z^2(nu_v+p_v/d)]
  }
  iv th=pt(0); bool any=false; for(auto&T:ths) if(T.it&&inU(T,u.j)){th=th+T.th;any=true;}
  if(any){ovd=ovd-th*(s.mu*(s.p*(s.mu+s.nu))); com=com-th*(s.nu*t1);}
  if(HYB){ n=0; out[n++]=com+inv(pt(u.dl))*ovd; if(u.dh!=u.dl) out[n++]=com+inv(pt(u.dh))*ovd; }
  else { iv id=inv(pt(u.j)); n=1; out[0]=com+id*ovd-(id*id)*(s.ze*(Z2*w.p)); }
}
static bool pieces(const Cell&u,const Cell&v,bool vact,const iv*bx,const Ch&ch,Pieces&P,double clip=2){
  ad x[4]; for(int i=0;i<4;i++){x[i]=K(bx[i]);x[i].g[i]=pt(1);}
  St s,w; state(u,x[0],x[3],s,true); state(v,x[1],x[3],w,vact); const ad&t=x[2];
  ad rho=K(0.0); if(vact){ rho=t*ainv(asqrt(s.V*w.V)); if(clip<1){rho.v.h=min(rho.v.h,clip);rho.v.n=min(rho.v.n,clip);if(-rho.v.n>rho.v.h)return false;} if(rho.v.h>=0.9999||rho.v.n>=0.9999) return false; }
  side(u,s,v,w,t,rho,ch.zu,ch.bu,vact,P.cu,P.nu_);
  if(vact){ side(v,w,u,s,t,rho,ch.zv,ch.bv,true,P.cv,P.nv_);
    iv th=pt(0);bool any=false; for(auto&T:ths) if(T.it&&inU(T,u.j)&&inU(T,v.j)){th=th+T.th;any=true;}
    if(any){ad c3=(pt(2)*th)*(t*(t*t)); for(int i=0;i<P.nu_;i++)P.cu[i]=P.cu[i]+c3;}
  } else { P.nv_=1; P.cv[0]=inv(pt(v.j))*(w.mu-K(A_)-B_*w.p); }
  P.C1=s.mu*w.mu-t*t; ad o=K(1.0)-t; P.C2=s.nu*w.nu-o*o; return true;}
static ll nbox,nbad,npair; static double worst=1e9;
static ll MAXB=4000000;
// maximise over y1,y2>=0 : e0 - y.C0 - sum rad|gE - y g|  (floats, only a choice)
static double phi_(const double*E,const double*a,const double*b,const double*rad,double y1,double y2){double s=E[4]-y1*a[4]-y2*b[4];for(int k=0;k<4;k++)s-=rad[k]*fabs(E[k]-y1*a[k]-y2*b[k]);return s;}
static double best1(const double*E,const double*a,const double*b,const double*rad,double y2,double&y1){ // max over y1 at kinks
  double B=phi_(E,a,b,rad,0,y2);y1=0;for(int k=0;k<4;k++)if(a[k]!=0){double y=(E[k]-y2*b[k])/a[k];if(y>0){double v=phi_(E,a,b,rad,y,y2);if(v>B){B=v;y1=y;}}}return B;}
static double besty(const double*E,const double*a,const double*b,const double*rad,double&y1,double&y2){
  double B=best1(E,a,b,rad,0,y1);y2=0; // concave in y2: ternary over [0,ymax]
  double ym=0;for(int k=0;k<4;k++)if(b[k]!=0)ym=max(ym,fabs(E[k]/b[k])+ (a[k]!=0?fabs(a[k]/b[k])*10:0)); ym=min(ym,200.0); if(ym==0)return B;
  double l=0,h=ym,t; for(int it=0;it<22;it++){double p=l+(h-l)*.382,q=l+(h-l)*.618; if(best1(E,a,b,rad,p,t)>best1(E,a,b,rad,q,t))h=q;else l=p;}
  double y=(l+h)/2,v=best1(E,a,b,rad,y,t); if(v>B){B=v;y1=t;y2=y;} return B;}
struct Box{double l[4],h[4];int dep;};
static bool Gexceeds(const Cell&u,iv m,iv c){bool pos;sgnp(u.j,pos);iv p=pt(u.j)-c;iv G=pos?m+(pt(1)-B_)*p:m-B_*p;return -G.n>A_.h;}
static bool run(const Cell&u,const Cell&v,bool vact,double tlo,double thi){ npair++;
  vector<Box> st; Box b0; b0.l[0]=u.lo;b0.h[0]=u.hi;b0.l[1]=v.lo;b0.h[1]=v.hi;b0.l[2]=tlo;b0.h[2]=thi;b0.l[3]=-CL.n;b0.h[3]=CH.h;b0.dep=0; st.push_back(b0); ll cnt=0;
  bool pu,pv; sgnp(u.j,pu);sgnp(v.j,pv);
  while(!st.empty()){ Box b=st.back();st.pop_back();nbox++; if(++cnt>MAXB){printf("  LIMIT pair %d[%s] d%d-%d , %d[%s] d%d-%d act %d\n",u.j,u.sml.c_str(),u.dl,u.dh,v.j,v.sml.c_str(),v.dl,v.dh,vact);nbad++;return false;}
    iv c=mk(b.l[3],b.h[3]),mu_=mk(b.l[0],b.h[0]),mv_=mk(b.l[1],b.h[1]);
    if(HYB&&(Gexceeds(u,mu_,c)||Gexceeds(v,mv_,c)))continue;
    iv pU=pt(u.j)-c,pV=pt(v.j)-c; iv MU=pu?mu_+pU:mu_,NU=pu?mu_:mu_-pU,MV=pv?mv_+pV:mv_,NV=pv?mv_:mv_-pV;
    { // necessary: t^2<=mu mu, (1-t)^2<=nu nu  -> contract t
      double x=max(0.0,(MU*MV).h),y=max(0.0,(NU*NV).h); double sx=nextafter(sqrt(x),INF),sy=nextafter(sqrt(y),INF);
      double lo=max(b.l[2],max(-sx,-(sy-1.0))),hi=min(b.h[2],min(sx,1.0+sy)); if(lo>hi)continue; b.l[2]=lo;b.h[2]=hi; }
    iv bx[4],cx[4]; double m[4],rad[4]; for(int i=0;i<4;i++){bx[i]=mk(b.l[i],b.h[i]);m[i]=0.5*(b.l[i]+b.h[i]);if(m[i]>b.h[i])m[i]=b.h[i];cx[i]=pt(m[i]);rad[i]=max(b.h[i]-m[i],m[i]-b.l[i]);}
    // reference point: if C1<0 at the centre move t into the convex set |t|<=sqrt(mu mu); then every feasible point is joined to it inside that set
    double clip=2; if(vact){ auto feas=[&](double t){iv p1=pt(u.j)-cx[3],p2=pt(v.j)-cx[3];iv a=pu?cx[0]+p1:cx[0],d=pv?cx[1]+p2:cx[1];return ((a*d)-pt(t)*pt(t)).n<=0;};
      if(!feas(m[2])){double q1=max(0.0,m[0]+max(u.j-m[3],0.0))*max(0.0,m[1]+max(v.j-m[3],0.0));double t=sqrt(q1)*(1-1e-13);if(m[2]<0)t=-t; if(t>=b.l[2]&&t<=b.h[2]&&feas(t)){m[2]=t;cx[2]=pt(t);rad[2]=max(b.h[2]-t,t-b.l[2]);}}
      if(feas(m[2])){iv q=(pt(MU.h)/(pt(MU.h)+pt(-u.eps.n)))*(pt(MV.h)/(pt(MV.h)+pt(-v.eps.n)));clip=isqrt(iv{min(q.n,0.0),q.h}).h;} }
    // choices at centre
    Ch ch; {double cc=m[3],puf=u.j-cc,pvf=v.j-cc,muu=m[0]+max(puf,0.),muv=m[1]+max(pvf,0.),nuu=muu-puf,nuv=muv-pvf,t=m[2];
      double du=HYB?2./(1./u.dl+1./u.dh):u.j,dv=HYB?2./(1./v.dl+1./v.dh):v.j; double a1=nuv+pvf/du,a2=nuu+puf/dv; ch.zu=(t>0&&a1>1e-9)?min(t/a1,50.):0;ch.zv=(t>0&&a2>1e-9)?min(t/a2,50.):0;
      if(vact){double Vu=muu+mid(u.eps),Vv=muv+mid(v.eps),rh=t/sqrt(Vu*Vv);rh=max(-.99,min(.99,rh));chooseb(u,rh,Vv/mid(v.eps),ch.bu);chooseb(v,rh,Vu/mid(u.eps),ch.bv);} }
    Pieces Pc,Pb; BADF=false; bool ok=true; int sp=0; double sb=-1;
    if(!pieces(u,v,vact,cx,ch,Pc)||!pieces(u,v,vact,bx,ch,Pb,clip)||BADF)ok=false;
    if(ok){ double g1[5],g2[5]; for(int k=0;k<4;k++){g1[k]=mid(Pb.C1.g[k]);g2[k]=mid(Pb.C2.g[k]);} g1[4]=-Pc.C1.v.n;g2[4]=-Pc.C2.v.n;
      double wm=1e9;
      for(int i=0;i<Pb.nu_&&ok;i++)for(int j=0;j<Pb.nv_&&ok;j++){ ad Eb=Pb.cu[i]+Pb.cv[j],Ec=Pc.cu[i]+Pc.cv[j]; double e[5];for(int k=0;k<4;k++)e[k]=mid(Eb.g[k]);e[4]=-Ec.v.n; double y1,y2;besty(e,g1,g2,rad,y1,y2); if(!(y1>=0&&y1<1e6))y1=0;if(!(y2>=0&&y2<1e6))y2=0;
        // rigorous: lower bound = lo(Ec - y1 C1 - y2 C2) - sum rad*|grad|
        iv v0=Ec.v-pt(y1)*Pc.C1.v-pt(y2)*Pc.C2.v; double neg=v0.n; double s[4];
        for(int k=0;k<4;k++){iv g=Eb.g[k]-pt(y1)*Pb.C1.g[k]-pt(y2)*Pb.C2.g[k]; double mg=max(g.n,g.h); if(!isfinite(g.n)||!isfinite(g.h))mg=INF; s[k]=rad[k]*mg; neg+=s[k];}
        if(!(neg<=0)||!isfinite(neg)){ok=false; for(int k=0;k<4;k++){double q=rad[k]*(0.3*max(fabs(Eb.g[k].n),fabs(Eb.g[k].h))+(Eb.g[k].h+Eb.g[k].n))+s[k]; if(q>sb){sb=q;sp=k;}}}
        else wm=min(wm,-neg); }
      if(ok){worst=min(worst,wm);continue;} }
    else { double wid=-1; for(int k=0;k<4;k++)if(rad[k]>wid){wid=rad[k];sp=k;} }
    double sm=0.5*(b.l[sp]+b.h[sp]); if(b.dep>90||b.h[sp]-b.l[sp]<1e-12){printf("  FAIL pair %d[%s] d%d-%d , %d[%s] d%d-%d act %d at m=%.6f %.6f t=%.6f c=%.6f\n",u.j,u.sml.c_str(),u.dl,u.dh,v.j,v.sml.c_str(),v.dl,v.dh,vact,m[0],m[1],m[2],m[3]);nbad++;return false;}
    Box p=b,q=b;p.h[sp]=sm;q.l[sp]=sm;p.dep=q.dep=b.dep+1;st.push_back(p);st.push_back(q);
  } return true;}
static void die(const string&s){printf("REJECT %s\n",s.c_str());exit(1);}
int MAIN(int argc,char**argv){
  if(argc<2)return 2; HYB=string(argv[1])=="h"; if(argc>3)MAXB=atoll(argv[3]); 
  load(); // decimals via strtod: +-1ulp enclosures (rounding mode independent)
  fesetround(FE_UPWARD); { volatile double a=1.0,b=3.0; if(!(-((-a)/b)<a/b)){puts("rounding");return 3;} }
  // recompute quantities needing rounding
  R.clear();RI.clear();FT.clear();X.clear(); load();
  ifstream f(argv[2]); string l; getline(f,l); {istringstream s(l);string a,b,c,d,e;s>>a>>b>>c>>d;CL=dec(a);CH=dec(b);TK[0]=a;TK[1]=b;
    double x=strtod(a.c_str(),0),y=strtod(b.c_str(),0); if(x==floor(x))CL=pt(x); if(y==floor(y))CH=pt(y); if(!(x<y))die("slice");
    A_=dec(c); double av=strtod(c.c_str(),0); if(!(av==0.8||argc>4))die("a"); B_=over1e4(atoll(d.c_str())); if(!(B_.lo()>0&&B_.h<1))die("b"); if(HYB){s>>e;LAM=over1e4(atoll(e.c_str()));if(atoll(e.c_str())<0)die("Lam"); if(!(floor(x)==floor(y)&&x>floor(x)))die("slice has integer");} else if(!(ceil(y)-floor(x)<=1))die("slice");
    TK[2]=e;}
  int nt;f>>nt;for(int i=0;i<nt;i++){Th t;f>>t.a>>t.b>>t.it;if(t.it<0)die("theta");t.th=over1e4(t.it);ths.push_back(t);}
  int nc;f>>nc;map<int,string> ej; ll lamk=HYB?atoll(TK[2].c_str()):10000;
  for(int i=0;i<nc;i++){Cell c;if(HYB)f>>c.j>>c.dl>>c.dh;else{f>>c.j;c.dl=c.dh=c.j;} f>>c.sml>>c.smh>>c.seps; ll k0,k1,z0,z1,r0=0,r1=0;f>>k0>>k1>>z0>>z1;if(HYB)f>>r0>>r1;
    c.ml=dec(c.sml);c.mh=dec(c.smh);if(atof(c.sml.c_str())==0)c.ml=pt(0);c.eps=dec(c.seps);if(!(c.eps.lo()>0))die("eps");if(!(-c.mh.n>c.ml.h&&c.ml.lo()>=0))die("cell");
    if(ej.count(c.j)&&ej[c.j]!=c.seps)die("eps not a function of j");ej[c.j]=c.seps;
    if(HYB&&(k0>10000||k1>10000))die("kappa>1");if(!HYB&&(k0<0||k1<0))die("kappa<0");if(z0<0||z1<0||r0<0||r1<0)die("sign");
    c.k0=over1e4(k0);c.k1=over1e4(k1);c.z0=over1e4(z0);c.z1=over1e4(z1);c.r0=over1e4(r0);c.r1=over1e4(r1);c.iz0=z0;c.iz1=z1;c.ir0=r0;c.ir1=r1;c.lo=-c.ml.n;c.hi=c.mh.h;
    int ne;f>>ne;ll qs=0;double C=0; for(int k=0;k<ne;k++){string t,d,rh,n0;ll q;f>>t; if(HYB)f>>d;else d=to_string(c.j); f>>rh>>n0>>q;if(q<0)die("q<0");qs+=q;string key=rkey(t[0],d,atof(rh.c_str()),atof(n0.c_str()));if(!RI.count(key))die("no ref "+key);if(q==0)continue;Ent e;e.r=RI[key];e.q=over1e4(q);c.e.push_back(e);C+=(-e.q.n>0?1:1)*(-R[e.r].cst>0? e.q.h*(-R[e.r].cst):(-e.q.n)*(-R[e.r].cst));}
    if(qs>lamk)die("weights above limit"); c.C=mk(-C,-C); if(!f)die("format");cells.push_back(c);}
  {string x;if(f>>x)die("trailing data");}
  printf("%s %s kind %c cells %d ",TK[0].c_str(),TK[1].c_str(),HYB?'h':'s',nc);fflush(stdout);
  bool pos;for(auto&c:cells)if(!sgnp(c.j,pos))die("sign of p");
  // range for t is unlimited: contraction inside run() starts from a big box
  for(size_t i=0;i<cells.size();i++)for(size_t j=i;j<cells.size();j++)run(cells[i],cells[j],true,-50,50);
  double wa=worst;
  if(!HYB){ int n0=(int)floor(-CL.n+1e-9); map<int,pair<double,string>> M; for(auto&c:cells)if(!M.count(c.j)||M[c.j].first<c.hi)M[c.j]=make_pair(c.hi,c.smh);
    for(auto&u:cells){ for(int j=1;j<=n0+8;j++){Cell v;v.j=v.dl=v.dh=j;v.ml=M.count(j)?dec(M[j].second):pt(0);v.mh=pt(3);v.sml="inact";v.eps=pt(1);v.lo=-v.ml.n;v.hi=3;if(!sgnp(j,pos))die("sign");v.k0=v.k1=v.z0=v.z1=v.r0=v.r1=pt(0);run(u,v,false,-50,50);}
      // tails: own value /d_v lower bound
      double vm=INF; iv cc=mk(-CL.n,CH.h); auto own=[&](int j,double m){iv p=pt(j)-cc;bool ps;sgnp(j,ps);iv x=(ps?pt(m)+(pt(1)-B_)*p:pt(m)-B_*p)-A_;return -(x/pt(j)).n;};
      for(int j=1;j<=n0+8;j++)vm=min(vm,own(j,3)); vm=min(vm,own(n0+9,0)); vm=min(vm,-(pt(1)-B_).n);
      // sum_u part on a grid of subintervals of m
      int N=64;for(int k=0;k<N;k++)for(int l=0;l<4;l++){double w=(u.hi-u.lo);double a=u.lo+w*k/N,b=min(u.hi,u.lo+w*(k+1)/N);iv m=mk(-(-a),b);if(k)m.n=-(u.lo+(-( -w*k/N))*0.999999);
        double cw=CH.h+CL.n;iv c=mk(-CL.n+cw*l/4*0.999999,min(CH.h,-CL.n+cw*(l+1)/4*1.000001)); ad am=K(m),ac=K(c);am.g[0]=pt(1);St s;state(u,am,ac,s,true); iv d=pt(u.j);
        iv val=(s.mu-K(A_)-B_*s.p+K(A_*u.C)).v/d-s.ka.v*(pt(0.25)-s.mu.v*s.nu.v/d)-s.ze.v*s.mu.v/d; for(auto&T:ths)if(T.it&&inU(T,u.j))val=val-T.th*(s.mu.v*s.p.v*(s.mu.v+s.nu.v)/d+s.nu.v*pt(0.25));
        val=val+pt(vm); if(!(val.n<0)){printf("  TAIL fail j=%d m~%.4f val %.5f\n",u.j,a,-val.n);nbad++;k=N;break;} worst=min(worst,-val.n);} } }
  printf("pairs %lld boxes %lld bad %lld %s\n",npair,nbox,nbad,nbad?"NOT OK":"EI-OK"); (void)wa; return nbad?1:0;}

#ifndef TEST
int main(int c,char**v){return MAIN(c,v);}
#endif
