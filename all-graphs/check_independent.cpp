// Independent exact checker, written only from PROOF_Y2.md. Method: F is expanded as an exact
// sparse polynomial in (pu,mu,pv,mv,t,y); per leaf an exact basis change to Bernstein form.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <string>
#include <vector>
#include <map>
#include <array>
#include <set>
#include <fstream>
#include <sstream>
#include <iostream>
#include <algorithm>
using namespace std;
[[noreturn]] void die(const string&s){ printf("REJECT: %s\n",s.c_str()); exit(1); }
template<int W> int bitlen(signed _BitInt(W) v){ // bit length of |v|
  unsigned _BitInt(W) u = v<0 ? -(unsigned _BitInt(W))v : (unsigned _BitInt(W))v;
  int n=0; for(int s=0;s<W;s+=64){ unsigned long long w=(unsigned long long)(u>>s); if(w) n=s+64-__builtin_clzll(w);} return n; }
const int RW=768; typedef signed _BitInt(RW) RI;
const int TW=896; typedef signed _BitInt(TW) TI;
RI mulc(RI a,RI b){ if(bitlen<RW>(a)+bitlen<RW>(b)>RW-3) die("internal overflow (Rat)"); return a*b; }
RI addc(RI a,RI b){ if(max(bitlen<RW>(a),bitlen<RW>(b))>RW-4) die("internal overflow (Rat)"); return a+b; }
RI gcdI(RI a,RI b){ if(a<0)a=-a; if(b<0)b=-b;
  while(b!=0){ if(bitlen<RW>(a)<=126&&bitlen<RW>(b)<=126){ __int128 x=(__int128)a,y=(__int128)b; while(y){__int128 r=x%y;x=y;y=r;} return (RI)x; } RI r=a%b;a=b;b=r;} return a; }
struct Rat{ RI n=0,d=1; Rat(){} Rat(long long x):n(x){} Rat(RI a,RI b){ if(b==0)die("zero denominator"); if(b<0){a=-a;b=-b;} RI g=gcdI(a,b); if(g>1){a/=g;b/=g;} n=a;d=b; } };
Rat operator+(const Rat&a,const Rat&b){ return Rat(addc(mulc(a.n,b.d),mulc(b.n,a.d)),mulc(a.d,b.d)); }
Rat operator*(const Rat&a,const Rat&b){ return Rat(mulc(a.n,b.n),mulc(a.d,b.d)); }
Rat operator-(const Rat&a){ Rat r=a; r.n=-r.n; return r; }
Rat operator-(const Rat&a,const Rat&b){ return a+(-b); }
Rat operator/(const Rat&a,const Rat&b){ return Rat(mulc(a.n,b.d),mulc(a.d,b.n)); }
int sgn(const Rat&a){ return a.n<0?-1:a.n>0; }
bool operator<(const Rat&a,const Rat&b){return sgn(a-b)<0;} bool operator<=(const Rat&a,const Rat&b){return sgn(a-b)<=0;}
bool operator==(const Rat&a,const Rat&b){return a.n==b.n&&a.d==b.d;}
string istr(RI v){ if(v==0)return "0"; bool g=v<0; if(g)v=-v; string s; while(v!=0){ s+=char('0'+(int)(v%10)); v/=10;} if(g)s+='-'; reverse(s.begin(),s.end()); return s; }
string str(const Rat&a){ return a.d==1?istr(a.n):istr(a.n)+"/"+istr(a.d); }
template<int W> double todbl(signed _BitInt(W) v,int&e){ int b=bitlen<W>(v); e=0; if(b>62){ e=b-62; v>>=e; } return (double)(long long)v; }
double rd(const Rat&a){ int e,f; double x=todbl<RW>(a.n,e),y=todbl<RW>(a.d,f); return ldexp(x/y,e-f); }
RI pint(const string&s,bool neg){ size_t i=0; bool g=false; if(neg&&s.size()&&s[0]=='-'){g=true;i=1;} if(i>=s.size()||s.size()>60)die("bad integer '"+s+"'"); RI v=0; for(;i<s.size();i++){ if(s[i]<'0'||s[i]>'9')die("bad integer '"+s+"'"); v=v*10+(s[i]-'0'); } return g?-v:v; }
Rat prat(const string&s){ size_t k=s.find('/'); if(k==string::npos)return Rat(pint(s,true),1); return Rat(pint(s.substr(0,k),true),pint(s.substr(k+1),false)); }
// ---------- polynomials
typedef array<unsigned char,6> Mon; typedef map<Mon,Rat> Poly;
Poly C(const Rat&c){ Poly p; if(sgn(c))p[Mon{}]=c; return p; }
Poly V(int i){ Mon m{}; m[i]=1; Poly p; p[m]=Rat(1); return p; }
Poly operator+(const Poly&a,const Poly&b){ Poly r=a; for(auto&x:b){ auto it=r.find(x.first); if(it==r.end())r[x.first]=x.second; else { it->second=it->second+x.second; if(!sgn(it->second))r.erase(it);} } return r; }
Poly operator*(const Poly&a,const Poly&b){ Poly r; for(auto&x:a)for(auto&y:b){ Mon m; for(int i=0;i<6;i++)m[i]=x.first[i]+y.first[i]; Rat c=x.second*y.second; auto it=r.find(m); if(it==r.end())r[m]=c; else it->second=it->second+c; } for(auto it=r.begin();it!=r.end();) if(!sgn(it->second))it=r.erase(it); else ++it; return r; }
Poly operator*(const Rat&c,const Poly&a){ return C(c)*a; }
Poly operator-(const Poly&a,const Poly&b){ return a+Rat(-1)*b; }
Rat ev(const Poly&p,const vector<Rat>&x){ Rat r; for(auto&q:p){ Rat c=q.second; for(int i=0;i<6;i++)for(int k=0;k<q.first[i];k++)c=c*x[i]; r=r+c;} return r; }
// ---------- certificate data
Rat a,c0,Bm,cmin_,cmax_,PM,NM; vector<pair<Rat,Rat>> kn; struct Cls{long long lo,hi;}; vector<Cls> cl;
struct Cell{ int k; bool hand; Rat pl,ph,ml,mh,kap,z0,z1,z2,w; bool zz()const{return !sgn(z0)&&!sgn(z1)&&!sgn(z2);} }; vector<Cell> ce;
vector<string> split(const string&l){ istringstream s(l); vector<string>v; string t; while(s>>t)v.push_back(t); return v; }
void need(bool b,const string&m){ if(!b)die(m); }
long long pl_(const string&s){ RI v=pint(s,false); if(v>1000000)die("class/count too large"); return (long long)v; }
bool rangeFull=true;
void loadMult(const char*f){
  ifstream in(f); if(!in)die("cannot open multiplier file"); vector<vector<string>> L; string l; while(getline(in,l)){auto v=split(l); if(v.size())L.push_back(v);}
  need(L.size()>4&&L[0].size()==4,"line 1"); a=prat(L[0][0]);cmin_=prat(L[0][1]);cmax_=prat(L[0][2]);Bm=prat(L[0][3]);
  size_t nk=pl_(L[1][0]); need(nk>=2&&L[1].size()==1+2*nk,"knots line"); for(size_t i=0;i<nk;i++)kn.push_back({prat(L[1][1+2*i]),prat(L[1][2+2*i])});
  size_t nc=pl_(L[2][0]); need(nc>=2&&L[2].size()==1+2*nc,"classes line"); for(size_t i=0;i<nc;i++)cl.push_back({pl_(L[2][1+2*i]),pl_(L[2][2+2*i])});
  need(L[3].size()==1,"cell count line"); size_t n=pl_(L[3][0]); need(L.size()==4+n,"number of cell lines");
  for(size_t i=0;i<n;i++){ auto&v=L[4+i]; need(v.size()==11,"cell line width"); Cell c; c.k=pl_(v[0]); need(v[1]=="0"||v[1]=="1","hand flag"); c.hand=v[1]=="1"; Rat*q[]={&c.pl,&c.ph,&c.ml,&c.mh,&c.kap,&c.z0,&c.z1,&c.z2,&c.w}; for(int j=0;j<9;j++)*q[j]=prat(v[2+j]); ce.push_back(c);} }
void checkMult(){
  Rat o(1),z(0);
  need(Rat(2,3)<a&&a<o,"2/3<a<1"); need(z<Bm&&Bm<a,"0<Bm<a"); c0=Rat(2)*a/(Rat(3)*a-Rat(2));
  need(o<c0,"c0>1"); need(z<cmin_&&c0<=cmin_,"cmin>=c0"); need(!sgn(cmax_)||cmin_<=cmax_,"cmax");
  if(!(cmin_==c0)||sgn(cmax_)) rangeFull=false;
  PM=(a+Bm)/(o-a); { Rat x=(a+Bm)/a,y=c0/(c0-o); NM=x<y?y:x; }
  Rat K=a/(c0*(c0-o)); need(a+K<o,"a'<1 (Lemma H')"); need(NM<c0,"NM<c0");
  need(!sgn(kn[0].first)&&!sgn(kn[0].second),"B(0)=0 at first knot"); for(size_t i=0;i<kn.size();i++){ need(z<=kn[i].second&&kn[i].second<=Bm,"0<=B<=Bm"); if(i)need(kn[i-1].first<kn[i].first,"knots increasing"); } need(PM<=kn.back().first,"last knot>=PM");
  need(cl[0].lo==1&&cl[0].hi==1,"class 0 is d=1"); long long nx=2; for(size_t i=1;i<cl.size();i++){ need(cl[i].lo==nx,"classes consecutive"); if(i+1<cl.size()){need(cl[i].hi>=cl[i].lo,"class interval");nx=cl[i].hi+1;} else need(cl[i].hi==0,"last class open"); }
  need(a*NM<=c0*Bm,"a NM<=c0 Bm"); need(a+Bm<=o,"a+Bm<=1"); need(a+Bm+(o-a)*NM<=Rat(3,2),"nu<=3/2"); need(PM*(a+Bm)<=Rat(4),"PM(a+Bm)<=4"); need(a+Bm<=PM,"a+Bm<=PM");
  int prev=0; for(auto&c:ce){need(c.k>=prev&&c.k<(int)cl.size(),"cell classes in order");prev=c.k;}
  for(size_t k=0;k<cl.size();k++){ vector<Cell*> v; for(auto&c:ce)if(c.k==(int)k)v.push_back(&c); need(v.size()>0,"class without cells"); need(v[0]->pl<=-NM,"p cover low"); need(PM<=v.back()->ph,"p cover high");
    for(size_t i=0;i<v.size();i++){ Cell&c=*v[i]; string id=" class "+to_string(k)+" strip "+to_string(i); if(i)need(v[i-1]->ph==c.pl,"strips adjacent"+id); need(c.pl<c.ph,"strip empty"+id); need(!(c.pl<z&&z<c.ph),"0 inside strip"+id); need(!sgn(c.ml),"m_lo=0"+id);
      Rat mb= z<=c.pl ? a+Bm-(o-a)*c.pl : a+Bm+a*c.ph; need(mb<=c.mh&&z<c.mh,"m cover"+id);
      if(z<c.ph){ bool ok=false; for(size_t j=0;j+1<kn.size();j++) if(kn[j].first<=c.pl&&c.ph<=kn[j+1].first)ok=true; need(ok,"strip crosses knot"+id); }
      need(z<=c.kap&&c.kap<=o,"kappa"+id); need(z<=c.w,"w"+id); for(auto p:{c.pl,c.ph})for(auto m:{c.ml,c.mh})need(z<=c.z0+c.z1*p+c.z2*m,"zeta>=0"+id); if(k==0)need(c.zz(),"zeta=0 in class 0"+id);
      if(c.hand)need(c.ph<=z&&k>0&&c.kap==o&&c.zz()&&!sgn(c.w),"hand cell"+id); } } }
// ---------- Lemma K2 at y=0
Rat Bv(const Rat&p){ if(sgn(p)<=0)return Rat(0); for(size_t j=0;j+1<kn.size();j++) if(p<=kn[j+1].first) return kn[j].second+(kn[j+1].second-kn[j].second)*((p-kn[j].first)/(kn[j+1].first-kn[j].first)); return Bm; }
Rat Bmin(const Rat&l,const Rat&h){ Rat m=Bv(l),x=Bv(h); if(x<m)m=x; for(auto&k:kn)if(l<=k.first&&k.first<=h&&k.second<m)m=k.second; return m; }
Rat sqrtlo(const Rat&x){ // floor(sqrt(x)*2^30)/2^30
  RI v=(mulc(x.n,(RI)1<<60))/x.d, lo=0,hi=(RI)1<<(bitlen<RW>(v)/2+1); while(hi-lo>1){RI m=(lo+hi)/2; if(m*m<=v)lo=m;else hi=m;} return Rat(lo,(RI)1<<30); }
long k2n=0;
Rat Btlo(const Rat&l,const Rat&h){ if(sgn(l)<0)return Rat(0); Rat f=Rat(1)-(Rat(1)-l)/c0; if(Rat(1)<f)f=Rat(1); if(sgn(f)<0)f=Rat(0); return Bmin(l,h)*f; }
void k2(Rat p1,Rat p2,Rat q1,Rat q2,int dep){ if(q2<p1)return; k2n++; if(dep>40)die("Lemma K2 fails near p="+to_string(rd(p1))+" q="+to_string(rd(q1)));
  Rat S1=p1+q1,S2=p2+q2,dl=(q1-p2)/Rat(2); if(sgn(dl)<0)dl=Rat(0); Rat add=Btlo(p1,p2)+Btlo(q1,q2)-a;
  if(sgn((Rat(1)-a)*S1+add)>=0)return; if(sgn((Rat(1,2)-a)*S2+sqrtlo(Rat(1)+dl*dl)+add)>=0)return;
  if(p2-p1<q2-q1){Rat m=(q1+q2)/Rat(2);k2(p1,p2,q1,m,dep+1);k2(p1,p2,m,q2,dep+1);} else {Rat m=(p1+p2)/Rat(2);k2(p1,m,q1,q2,dep+1);k2(m,p2,q1,q2,dep+1);} }
// ---------- F
struct Side{ Poly p,m,mu,nu,D,B,G,b,zeta,dU,Low,Peel; };
Poly y_,t_,s_,one;
Side side(const Cell&c,int off){ Side S; S.p=V(off);S.m=V(off+1); if(sgn(c.pl)>=0){S.mu=S.m+S.p;S.nu=S.m;S.D=S.mu;} else {S.mu=S.m;S.nu=S.m-S.p;S.D=S.nu;}
  if(sgn(c.ph)>0){ size_t j=0; while(!(kn[j].first<=c.pl&&c.ph<=kn[j+1].first))j++; Rat b1=(kn[j+1].second-kn[j].second)/(kn[j+1].first-kn[j].first); S.B=C(kn[j].second-b1*kn[j].first)+b1*S.p; }
  S.G=S.mu-C(a)*(one-y_)*S.p; S.zeta=C(c.z0)+c.z1*S.p+c.z2*S.m; long long hi=cl[c.k].hi,lo=cl[c.k].lo; Poly py=one+S.p*y_; S.dU=hi?Rat(hi)*y_:py; S.Low=py-Rat(lo)*y_;
  S.Peel=C(a)+Bm*(s_*S.dU)-(S.G+s_*(py-S.dU)*S.B); return S; }
struct Opt{ Poly E,inv,dy; bool full; }; // inv = E/d, dy = d*y
Opt opt(const Cell&c,const Side&S,int o){ long long d=o?cl[c.k].hi:cl[c.k].lo; Opt r; if(d){r.full=false;r.E=one;r.inv=C(Rat((RI)1,(RI)d));r.dy=Rat(d)*y_;} else {r.full=true;r.E=one+S.p*y_;r.inv=y_;r.dy=r.E;} return r; }
struct Comp{ array<Poly,15> q; int n[6]; int nY; }; // F = q0+zu q1+zu^2 q2+zv q3+zv^2 q4 + sum Y_k q[5+k]
void half(const Cell&c,const Side&U,const Opt&O,const Side&W,Poly&r0,Poly&r1,Poly&r2){ // D_u E_u e(u;v)
  Poly tt=t_*(one-t_); Poly g=U.G+s_*(one+U.p*y_-O.dy)*U.B;
  r0=U.D*((O.E+O.inv)*g-a*O.E-s_*(O.dy-y_)*W.B*O.E-U.zeta*U.mu*O.E)+c.kap*(tt*O.E-U.m*O.inv*U.D)-(c.w*c.w)*(U.D*(U.mu*U.p*(U.mu+U.nu)*O.inv+U.nu*tt*O.E));
  r1=Rat(2)*(U.zeta*t_*O.E*U.D); r2=Rat(-1)*(U.zeta*U.D*(W.nu*O.E+W.p*O.inv)); }
Comp build(int i,int j,int ou,int ov){ const Cell&cu=ce[i],&cv=ce[j]; Side U=side(cu,0),W=side(cv,2); Opt P=opt(cu,U,ou),Q=opt(cv,W,ov); Comp K; Poly u0,u1,u2,v0,v1,v2; half(cu,U,P,W,u0,u1,u2); half(cv,W,Q,U,v0,v1,v2);
  Poly fu=W.D*Q.E,fv=U.D*P.E,tt=t_*(one-t_),mt=one-t_; K.q[0]=fu*u0+fv*v0+(Rat(2)*cu.w*cv.w)*(t_*t_*t_*fu*fv); K.q[1]=fu*u1;K.q[2]=fu*u2;K.q[3]=fv*v1;K.q[4]=fv*v2;
  Rat M(-1); Poly C1=U.mu*W.mu-t_*t_,C2=U.nu*W.nu-mt*mt,DD=U.D*W.D; K.q[5]=M*C1;K.q[6]=M*C2;K.q[7]=M*(DD*C1);K.q[8]=M*(DD*C2);K.q[9]=M*U.Peel;K.q[10]=M*W.Peel;K.q[11]=M*U.Low;K.q[12]=M*W.Low; K.nY=8;
  if(cu.k==0){ K.nY=10; K.q[13]=M*(tt-U.mu*U.nu); Poly gU=U.G+s_*(one+U.p*y_-U.dU)*U.B,gV=W.G+s_*(one+W.p*y_-W.dU)*W.B; K.q[14]=M*(U.D*(C(a)+Bm*(s_*(W.dU-y_))+U.m-gU-gV)-tt); }
  bool xu=sgn(cu.w)||!cu.zz(),xv=sgn(cv.w)||!cv.zz(); K.n[0]=xu?4:3;K.n[1]=xu?3:2;K.n[2]=xv?4:3;K.n[3]=xv?3:2;K.n[4]=(sgn(cu.w)&&sgn(cv.w))?3:2;K.n[5]=2+P.full+Q.full;
  for(int k=0;k<5+K.nY;k++)for(auto&x:K.q[k])for(int r=0;r<6;r++)if(x.first[r]>K.n[r])die("degree bound of 7.4 violated in variable "+to_string(r)+" component "+to_string(k)); return K; }
struct Ten{ int n[6]; int sz; Rat den; array<vector<TI>,15> q; int nq; };
RI lcmI(RI x,RI y){ return mulc(x/gcdI(x,y),y); }
Ten tens(const Comp&K){ Ten T; T.sz=1; for(int r=0;r<6;r++){T.n[r]=K.n[r];T.sz*=K.n[r]+1;} T.nq=5+K.nY; RI L=1; for(int k=0;k<T.nq;k++)for(auto&x:K.q[k])L=lcmI(L,x.second.d); T.den=Rat(L,1);
  for(int k=0;k<T.nq;k++){ T.q[k].assign(T.sz,0); for(auto&x:K.q[k]){ int ix=0; for(int r=0;r<6;r++)ix=ix*(T.n[r]+1)+x.first[r]; T.q[k][ix]=(TI)mulc(x.second.n,L/x.second.d);} } return T; }
Rat binom(int n,int k){ long long r=1; for(int i=0;i<k;i++)r=r*(n-i)/(i+1); return Rat(r); }
struct Ax{ int n; vector<vector<TI>> M; RI den; int bits; };
Rat pw(Rat x,int k){Rat r(1);while(k--)r=r*x;return r;}
Ax axis(int n,const Rat&l,const Rat&h){ Ax A; A.n=n; vector<vector<Rat>> R(n+1,vector<Rat>(n+1)); RI L=1; for(int r=0;r<=n;r++)for(int k=0;k<=n;k++){ Rat s; for(int j=0;j<=min(r,k);j++) s=s+binom(r,j)/binom(n,j)*binom(k,j)*pw(l,k-j)*pw(h-l,j); R[r][k]=s; L=lcmI(L,s.d);} A.M.assign(n+1,vector<TI>(n+1)); A.bits=0; for(int r=0;r<=n;r++)for(int k=0;k<=n;k++){ RI v=mulc(R[r][k].n,L/R[r][k].d); A.bits=max(A.bits,bitlen<RW>(v)); A.M[r][k]=(TI)v; } A.den=L; return A; }
struct Box{ Rat l[6],h[6]; };
int maxbits(const vector<TI>&v){ unsigned _BitInt(TW) o=0; for(auto&x:v)o|= x<0?-(unsigned _BitInt(TW))x:(unsigned _BitInt(TW))x; int n=0; for(int s=0;s<TW;s+=64){unsigned long long w=(unsigned long long)(o>>s); if(w)n=s+64-__builtin_clzll(w);} return n; }
double minAll=1e300; RI maxY=0,maxZ=0; long nt=0,nl=0; int maxdep=0; size_t minT=1e9,maxT=0; int peakbits=0;
Rat lastScale;
vector<TI> bern(const Ten&T,const Box&B,RI zu,RI zv,const vector<RI>&Y){ vector<TI> f(T.sz,0); vector<RI> co={4096,64*zu,zu*zu,64*zv,zv*zv}; for(auto&x:Y)co.push_back(x);
  for(int k=0;k<T.nq;k++)if(co[k]!=0){ if(maxbits(T.q[k])+bitlen<RW>(co[k])+6>TW-2)die("internal overflow (leaf)"); TI c=(TI)co[k]; for(int i=0;i<T.sz;i++)if(T.q[k][i]!=0)f[i]+=c*T.q[k][i]; }
  Rat sc=T.den*Rat(4096); int st=T.sz; vector<TI> tmp; for(int r=0;r<6;r++){ int m=T.n[r]+1; st/=m; Ax A=axis(T.n[r],B.l[r],B.h[r]); int b=maxbits(f)+A.bits+4; peakbits=max(peakbits,b); if(b>TW-2)die("internal overflow (axis)"); sc=sc*Rat(A.den,1);
    for(int o=0;o<T.sz;o+=st*m)for(int i=0;i<st;i++){ TI v[8],w[8]; for(int k=0;k<m;k++)v[k]=f[o+i+k*st]; for(int q=0;q<m;q++){TI s=0; for(int k=0;k<m;k++)if(A.M[q][k]!=0&&v[k]!=0)s+=A.M[q][k]*v[k]; w[q]=s;} for(int k=0;k<m;k++)f[o+i+k*st]=w[k]; } }
  lastScale=sc; return f; }
struct Root{int i,j;}; vector<Root> roots; vector<string> TL; size_t pos=0;
bool quiet=false; vector<Ten> cur; int failCount=0; int curR;
void walk(Box&B,int dep,bool test){ if(pos>=TL.size())die("tree file ends inside a tree"); if(dep>200)die("tree too deep"); auto v=split(TL[pos]); size_t ln=++pos; if(v.empty())die("empty line in tree"); maxdep=max(maxdep,dep);
  if(v[0]=="S"){ if(v.size()!=2||v[1].size()!=1||v[1][0]<'0'||v[1][0]>'5')die("bad split line "+to_string(ln)); int k=v[1][0]-'0'; Rat l=B.l[k],h=B.h[k],m=(l+h)/Rat(2); B.h[k]=m; walk(B,dep+1,test); B.h[k]=h;B.l[k]=m; walk(B,dep+1,test); B.l[k]=l; return; }
  if(v[0]!="L")die("incomplete tree at line "+to_string(ln)+" ('"+v[0]+"')");
  int nY=ce[roots[curR].i].k==0?10:8; auto no=[&](int c){return ce[c].k==0?1:2;}; int nc=no(roots[curR].i)*no(roots[curR].j); if(v.size()!=(size_t)(3+nY*nc))die("leaf width at line "+to_string(ln)); nl++;
  RI zu=pint(v[1],false),zv=pint(v[2],false); maxZ=max(maxZ,max(zu,zv)); if(bitlen<RW>(zu)>80||bitlen<RW>(zv)>80)die("z too large");
  for(int c=0;c<nc;c++){ vector<RI> Y; for(int k=0;k<nY;k++){Y.push_back(pint(v[3+c*nY+k],false)); maxY=max(maxY,Y.back());} nt++; if(!test)continue; auto f=bern(cur[c],B,zu,zv,Y); minT=min(minT,f.size());maxT=max(maxT,f.size()); TI mn=f[0]; for(auto&x:f)if(x<mn)mn=x; int e1; double d=todbl<TW>(mn,e1); int e2; double g=todbl<RW>(lastScale.n,e2); d=ldexp(d/g,e1-e2)*rd(Rat((RI)1,lastScale.d)); minAll=min(minAll,d);
    if(mn<0)die("leaf fails: tree line "+to_string(ln)+" root "+to_string(roots[curR].i)+" "+to_string(roots[curR].j)+" combination "+to_string(c)+" min coefficient "+to_string(d)); } }
vector<Ten> tensors(int i,int j){ vector<Ten> v; for(int o=0;o<(ce[i].k?2:1);o++)for(int q=0;q<(ce[j].k?2:1);q++)v.push_back(tens(build(i,j,o,q))); return v; }
Box rootbox(int i,int j){ Box B; const Cell&u=ce[i],&v=ce[j]; Rat l[]={u.pl,u.ml,v.pl,v.ml,Rat(-1,2),sgn(cmax_)?Rat(1)/cmax_:Rat(0)},h[]={u.ph,u.mh,v.ph,v.mh,Rat(2),Rat(1)/cmin_}; for(int k=0;k<6;k++){B.l[k]=l[k];B.h[k]=h[k];} return B; }
int main(int argc,char**argv){ setvbuf(stdout,0,_IOLBF,0); if(argc<3)die("usage: chk11 mult.txt tree [progressfile] | chk11 mult.txt eval");
  one=C(Rat(1)); y_=V(5); t_=V(4); loadMult(argv[1]);
  c0=Rat(2)*a/(Rat(3)*a-Rat(2)); s_=one-c0*y_;
  if(string(argv[2])=="eval"){ // stdin lines: i j ou ov  zu zv Y0..Y9(ints)  x0..x5  [box l0 h0..l5 h5]; prints poly value and Bernstein value
    string l; map<array<int,4>,Comp> cache; while(getline(cin,l)){ auto v=split(l); array<int,4> k; for(int r=0;r<4;r++)k[r]=atoi(v[r].c_str()); if(!cache.count(k)){cache.clear();cache[k]=build(k[0],k[1],k[2],k[3]);} struct{Comp&first;}K{cache[k]}; RI zu=pint(v[4],false),zv=pint(v[5],false); vector<RI> Y; for(int r=0;r<K.first.nY;r++)Y.push_back(pint(v[6+r],false)); vector<Rat> x; for(int r=0;r<6;r++)x.push_back(prat(v[16+r]));
      Rat u(zu,64),w(zv,64); Rat F=ev(K.first.q[0],x)+u*ev(K.first.q[1],x)+u*u*ev(K.first.q[2],x)+w*ev(K.first.q[3],x)+w*w*ev(K.first.q[4],x); for(int r=0;r<K.first.nY;r++)F=F+Rat(Y[r],4096)*ev(K.first.q[5+r],x);
      if(v.size()<34){auto*n=K.first.n;printf("%s - %d %d %d %d %d %d\n",str(F).c_str(),n[0],n[1],n[2],n[3],n[4],n[5]);continue;}
      Box B; for(int r=0;r<6;r++){B.l[r]=prat(v[22+2*r]);B.h[r]=prat(v[23+2*r]);} auto f=bern(tens(K.first),B,zu,zv,Y); auto*n=K.first.n; vector<Rat> g; for(auto&z:f)g.push_back(Rat((RI)z,1)/lastScale);
      for(int r=5;r>=0;r--){ Rat X=(x[r]-B.l[r])/(B.h[r]-B.l[r]); vector<Rat> h; for(size_t q=0;q<g.size();q+=n[r]+1){Rat s; for(int e=0;e<=n[r];e++)s=s+binom(n[r],e)*pw(X,e)*pw(Rat(1)-X,n[r]-e)*g[q+e]; h.push_back(s);} g=h; }
      printf("%s %s %d %d %d %d %d %d\n",str(F).c_str(),str(g[0]).c_str(),n[0],n[1],n[2],n[3],n[4],n[5]); } return 0; }
  checkMult(); k2(-NM,PM,-NM,PM,0); printf("multiplier file OK: a=%s c0=%s Bm=%s PM=%s NM=%s classes=%zu cells=%zu; Lemma K2 at y=0 OK (%ld boxes)\n",str(a).c_str(),str(c0).c_str(),str(Bm).c_str(),str(PM).c_str(),str(NM).c_str(),cl.size(),ce.size(),k2n);
  for(int i=0;i<(int)ce.size();i++)for(int j=i;j<(int)ce.size();j++) if(!(ce[i].hand&&ce[j].hand)&&!(ce[i].k==0&&ce[j].k==0))roots.push_back({i,j});
  { ifstream in(argv[2]); if(!in)die("cannot open tree"); string l; while(getline(in,l))TL.push_back(l); }
  set<int> done; FILE*pf=0; if(argc>3){ ifstream p(argv[3]); string l; while(getline(p,l)){ auto v=split(l); if(v.size()==6&&v[0]=="ok"&&v[5]=="."){done.insert(atoi(v[1].c_str())); minAll=min(minAll,atof(v[2].c_str())); minT=min(minT,(size_t)atol(v[3].c_str())); maxT=max(maxT,(size_t)atol(v[4].c_str()));} } pf=fopen(argv[3],"a"); fprintf(pf,"\n"); }
  // pass 1: complete structure of the file; pass 2: the tests (restartable per root)
  for(int pass=0;pass<2;pass++){ pos=0;nl=nt=0; for(curR=0;curR<(int)roots.size();curR++){ auto r=roots[curR]; string want="R "+to_string(r.i)+" "+to_string(r.j); if(pos>=TL.size()||TL[pos]!=want)die("expected root '"+want+"' at tree line "+to_string(pos+1)+", found '"+(pos<TL.size()?TL[pos]:string("EOF"))+"'"); pos++; bool test=pass&&!done.count(curR); if(test)cur=tensors(r.i,r.j); Box B=rootbox(r.i,r.j); if(test)for(auto&T:cur){size_t z=T.sz;minT=min(minT,z);maxT=max(maxT,z);}
      walk(B,0,test); if(test&&pf){fprintf(pf,"ok %d %.17g %zu %zu .\n",curR,minAll,minT,maxT);fflush(pf);} }
    if(pos!=TL.size())die("extra lines after the last tree"); if(!pass)printf("tree structure OK: %zu roots, %ld leaves, %ld tests, depth %d\n",roots.size(),nl,nt,maxdep); }
  printf("%s: %zu roots, %ld leaves, %ld Bernstein tests, depth %d, min coefficient %.4g, max Y %.6g, max z %.6g, tensor sizes %zu..%zu, peak bits %d\n",rangeFull?"ACCEPT (all y in (0,1/c0])":"ACCEPT ONLY FOR A PARTIAL y RANGE",roots.size(),nl,nt,maxdep,minAll,rd(Rat(maxY,4096)),rd(Rat(maxZ,64)),minT,maxT,peakbits); return 0; }
