#!/usr/bin/env python3
"""Exact checker for the certificate of PROOF_Y2_n7.md.  Integers only (numpy object arrays with a common denominator).
usage: check_full.py mult.txt tree.txt      (shares no code with the generator gz.cpp)
This is chkz.py with four additions: the certificate must cover ALL c >= c0 (cmin = c0, cmax = 0); class 0 cells come first and strips are in file order;
the declared degrees of section 7.4 are confirmed by exact degree arithmetic on the formula of F for every root and option; intervals must be non-empty."""
import sys
import numpy as np
from fractions import Fraction as Q
from math import comb,gcd,isqrt
def need(c,msg='check failed'):
    if not c: raise SystemExit('REJECTED: '+str(msg))
class Deg:
    """upper bounds for the degrees in (p_u,m_u,p_v,m_v,t,y); d = None is the zero polynomial"""
    def __init__(s,d): s.d=d
    @staticmethod
    def of(x):
        if isinstance(x,Deg): return x
        if isinstance(x,A): return Deg((0,)*6 if any(np.ravel(x.n)) else None)
        return Deg((0,)*6 if x!=0 else None)
    def __add__(s,o): o=Deg.of(o);return o if s.d is None else s if o.d is None else Deg(tuple(map(max,s.d,o.d)))
    def __mul__(s,o): o=Deg.of(o);return Deg(None if s.d is None or o.d is None else tuple(x+y for x,y in zip(s.d,o.d)))
    def __neg__(s): return s
    __radd__=__sub__=__rsub__=__add__;__rmul__=__mul__
class A:
    """array of rationals n/d, n an object array of ints, d a positive int"""
    __slots__=('n','d')
    def __init__(s,n,d=1): s.n=n;s.d=d
    def __add__(s,o):
        if isinstance(o,Deg): return NotImplemented
        o=lift(o)
        if s.d==o.d: return A(s.n+o.n,s.d)
        g=gcd(s.d,o.d);return A(s.n*(o.d//g)+o.n*(s.d//g),s.d//g*o.d)
    __radd__=__add__
    def __neg__(s): return A(-s.n,s.d)
    def __sub__(s,o): return NotImplemented if isinstance(o,Deg) else s+(-lift(o))
    def __rsub__(s,o): return lift(o)+(-s)
    def __mul__(s,o):
        if isinstance(o,Deg): return NotImplemented
        o=lift(o);return A(s.n*o.n,s.d*o.d)
    __rmul__=__mul__
def lift(x):
    if isinstance(x,A): return x
    x=Q(x);return A(np.array(x.numerator,dtype=object),x.denominator)
def grid(l,h,D,axis):
    v=[l+(h-l)*Q(k,D) for k in range(D+1)];d=1
    for x in v: d=d*x.denominator//gcd(d,x.denominator)
    sh=[1]*6;sh[axis]=D+1;return A(np.array([int(x*d) for x in v],dtype=object).reshape(sh),d)
def bernmat(D):
    """integer matrix M and denominator r: Bernstein coefficients = (M/r) * values at the D+1 equidistant nodes"""
    n=D+1;T=[[Q(comb(D,k))*Q(i,D)**k*(1-Q(i,D))**(D-k) for k in range(n)]+[Q(i==k) for k in range(n)] for i in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if T[r][c]);T[c],T[p]=T[p],T[c];T[c]=[x/T[c][c] for x in T[c]]
        for r in range(n):
            if r!=c and T[r][c]: T[r]=[x-T[r][c]*y for x,y in zip(T[r],T[c])]
    M=[r[n:] for r in T];d=1
    for r in M:
        for x in r: d=d*x.denominator//gcd(d,x.denominator)
    return np.array([[int(x*d) for x in r] for r in M],dtype=object),d
BM={D:bernmat(D) for D in (2,3,4)}
class Cert:
    def __init__(C,f):
        L=[l.split() for l in open(f) if l.strip()];C.a,cm,cM,C.Bm=map(Q,L[0]);C.y1=1/cm;C.y0=1/cM if cM else Q(0)
        nk=int(L[1][0]);v=list(map(Q,L[1][1:]));need(len(v)==2*nk);C.kn=v[0::2];C.kb=v[1::2]
        nd=int(L[2][0]);v=list(map(int,L[2][1:]));need(len(v)==2*nd);C.lo=v[0::2];C.hi=v[1::2]                      # hi = 0 means c+p
        C.NC=int(L[3][0]);R=L[4:];need(len(R)==C.NC and all(len(l)==11 for l in R));C.cl=[int(l[0]) for l in R];C.hand=[l[1]=='1' for l in R];C.re=[tuple(map(Q,l[2:6])) for l in R]
        C.kap,C.z0,C.z1,C.z2,C.w=[[Q(l[k]) for l in R] for k in range(6,11)];C.c0=2*C.a/(3*C.a-2);C.PM=(C.a+C.Bm)/(1-C.a);C.B=[C.aff(i) for i in range(C.NC)]
    def aff(C,i):
        l,h=C.re[i][:2]
        if h<=0: return Q(0),Q(0)
        for x0,x1,b0,b1 in zip(C.kn,C.kn[1:],C.kb,C.kb[1:]):
            if x0<=l and h<=x1: s=(b1-b0)/(x1-x0);return b0-s*x0,s
        need(False,'cell not inside a knot interval')
    def Bf(C,p):
        if p<=0: return Q(0)
        for x0,x1,b0,b1 in zip(C.kn,C.kn[1:],C.kb,C.kb[1:]):
            if p<=x1: return b0+(b1-b0)*(p-x0)/(x1-x0)
        need(False)
    def static(C):
        a,Bm,c0,PM=C.a,C.Bm,C.c0,C.PM;need(Q(2,3)<a<1 and 0<Bm<a and C.y0==0 and C.y1==1/c0,'the certificate must cover all c >= c0')
        need(C.cl==sorted(C.cl),'cells must be ordered by class')
        need(C.kn[0]==0 and C.kb[0]==0 and all(x<y for x,y in zip(C.kn,C.kn[1:])) and C.kn[-1]>=PM and all(0<=b<=Bm for b in C.kb),'B')
        n=len(C.lo);need(C.lo[0]==C.hi[0]==1 and C.lo[1]==2 and C.hi[-1]==0 and all(C.lo[k]==C.hi[k-1]+1 and C.hi[k]>=C.lo[k] for k in range(1,n-1)) and n>=3 and C.lo[-1]==C.hi[-2]+1,'degree classes')
        NM=max((a+Bm)/a,c0/(c0-1));need(a*NM<=c0*Bm);need(a+Bm<=1 and a+Bm+(1-a)*NM<=Q(3,2) and PM*(a+Bm)<=4,'range of t')
        for k in range(n):
            pos=-NM
            for i in range(C.NC):
                if C.cl[i]!=k: continue
                l,h,x,z=C.re[i];need((l==pos or (pos==-NM and l<=pos)) and l<h and (h<=0 or l>=0) and x==0 and z>=(a+Bm-(1-a)*l if l>=0 else a+Bm+a*h),('cell',i));pos=h
            need(pos>=PM)
        for i in range(C.NC):
            l,h,x,z=C.re[i];need(0<=C.cl[i]<n and 0<=C.kap[i]<=1 and C.w[i]>=0)
            for p in (l,h):
                for m in (x,z): need(C.z0[i]+C.z1[i]*p+C.z2[i]*m>=0,('zeta',i))
            if C.hand[i]: need(h<=0 and C.cl[i]>0 and C.kap[i]==1 and C.z0[i]==C.z1[i]==C.z2[i]==C.w[i]==0)
            if C.cl[i]==0: need(C.z0[i]==C.z1[i]==C.z2[i]==0)
        C.NM=NM;C.K2()
    def K2(C):
        """section 6.2: h(p,q) = Phi(K_2) - a - a(p+q) + Bt(p) + Bt(q) >= 0 on -NM <= p <= q <= PM; Bt(p) = B(p) min(1, 1-(1-p)/c0)"""
        a,c0=C.a,C.c0;cnt=0
        def lowB(l,h): return min([C.Bf(l),C.Bf(h)]+[b for x,b in zip(C.kn,C.kb) if l<x<h])*max(Q(0),min(Q(1),1-(1-l)/c0))
        def lsqrt(x): N=10**6;return Q(isqrt(int(x*N*N)),N)
        st=[(-C.NM,C.PM,-C.NM,C.PM,0)]
        while st:
            pl,ph,ql,qh,d=st.pop()
            if pl>qh: continue
            dm=max(Q(0),(ql-ph)/2);b=lowB(pl,ph)+lowB(ql,qh)-a;cnt+=1
            if (1-a)*(pl+ql)+b>=0 or (Q(1,2)-a)*(ph+qh)+lsqrt(1+dm*dm)+b>=0: continue
            need(d<26,('K2',pl,ph,ql,qh));c=(pl+ph)/2;e=(ql+qh)/2
            st+= [(pl,c,ql,qh,d+1),(c,ph,ql,qh,d+1)] if d%2==0 else [(pl,ph,ql,e,d+1),(pl,ph,e,qh,d+1)]
        C.k2n=cnt
    def side(C,i,o,p,m,y):
        a=C.a;k=C.cl[i];pos=C.re[i][0]>=0;mu,nu=(m+p,m) if pos else (m,m-p);b=a*(1-y);s=1-C.c0*y;f=1+p*y;full=C.hi[k]==0 and o==1;dU=f if C.hi[k]==0 else C.hi[k]*y
        if full: e=f;X=y;dl=f                                     # e*(1/d) = X ; dl = d y
        else: d=(C.lo[k],C.hi[k])[o];e=lift(1);X=lift(Q(1,d));dl=d*y
        B=C.B[i][0]+C.B[i][1]*p;G=mu-b*p
        return dict(p=p,m=m,mu=mu,nu=nu,D=mu if pos else nu,e=e,X=X,dl=dl,dU=dU,B=B,g=G+s*(f-dl)*B,gU=G+s*(f-dU)*B,k=C.kap[i],z=C.z0[i]+C.z1[i]*p+C.z2[i]*m,w=C.w[i],s=s,leaf=k==0,low=f-C.lo[k]*y)
    def F(C,i,oi,j,oj,p,m,q,r,t,y,z,Y):
        u=C.side(i,oi,p,m,y);v=C.side(j,oj,q,r,y);a=C.a;s=u['s'];tt=t*(1-t);t2=t*t;T=0;DD=u['D']*v['D']
        for c,o,h in ((u,v,z[0]),(v,u,z[1])):
            De=o['D']*o['e']                                       # everything is multiplied by D_u D_v e_u e_v
            T=T+((c['e']+c['X'])*c['g']-a*c['e']-s*(c['dl']-y)*c['e']*o['B'])*c['D']*De
            T=T+c['k']*(tt*c['e']-c['m']*c['X']*c['D'])*De
            T=T+c['z']*((2*h*t-c['mu'])*c['e']-h*h*(o['nu']*c['e']+o['p']*c['X']))*c['D']*De
            T=T-c['w']*c['w']*(c['mu']*c['p']*(c['mu']+c['nu'])*c['X']+c['nu']*tt*c['e'])*c['D']*De
        T=T+2*u['w']*v['w']*t2*t*DD*u['e']*v['e']
        T=T-(Y[0]+Y[2]*DD)*(u['mu']*v['mu']-t2)-(Y[1]+Y[3]*DD)*(u['nu']*v['nu']-(1-t)*(1-t))
        for c,k in ((u,0),(v,1)): T=T-Y[4+k]*(a+c['dU']*s*C.Bm-c['gU'])-Y[6+k]*c['low']
        if u['leaf']: T=T-Y[8]*(tt-u['mu']*u['nu'])-Y[9]*(u['D']*(a+s*(v['dU']-y)*C.Bm+u['m']-u['gU']-v['gU'])-tt)
        return T
    def deg(C,i,oi,j,oj):
        f=lambda q:(4,3) if C.w[q] or C.z0[q] or C.z1[q] or C.z2[q] else (3,2);g=lambda q,o:int(C.hi[C.cl[q]]==0 and o==1)
        return f(i)+f(j)+(3 if C.w[i]*C.w[j]>0 else 2,2+g(i,oi)+g(j,oj))
    def degcheck(C):
        var=[Deg(tuple(int(i==k) for i in range(6))) for k in range(6)];cnt=0
        for i,j in C.roots():
            for o,q in C.opts(i,j):
                T=C.F(i,o,j,q,*var,[Q(1),Q(1)],[Q(1)]*(8+2*(C.cl[i]==0)));need(all(x<=y for x,y in zip(T.d,C.deg(i,o,j,q))),('degree',i,o,j,q,T.d));cnt+=1
        return cnt
    def coeffs(C,key,B,z,Y):
        dg=C.deg(*key);g=[grid(l,h,D,k) for k,((l,h),D) in enumerate(zip(B,dg))];T=C.F(*key,*g,z,Y);v=np.broadcast_to(T.n,tuple(D+1 for D in dg));d=T.d
        for k,D in enumerate(dg): M,r=BM[D];v=np.moveaxis(np.tensordot(M,v,axes=(1,k)),0,k);d*=r
        return v,d
    def roots(C): return [(i,j) for i in range(C.NC) for j in range(i,C.NC) if not (C.hand[i] and C.hand[j]) and (C.cl[i] or C.cl[j])]
    def opts(C,i,j): return [(o,q) for o in range(2 if C.cl[i] else 1) for q in range(2 if C.cl[j] else 1)]
    def box(C,i,j): return (C.re[i][:2],C.re[i][2:],C.re[j][:2],C.re[j][2:],(Q(-1,2),Q(2)),(C.y0,C.y1))
def main(mf,tf):
    C=Cert(mf);C.static();print('static conditions OK, K_2 check:',C.k2n,'boxes; degree bounds confirmed for',C.degcheck(),'root/option pairs',flush=True);seen=[];it=(l.split() for l in open(tf));nl=nt=0;mn=None;dep=0;mxy=0;mz=0
    for r in it:
        need(r[0]=='R');i,j=map(int,r[1:]);seen.append((i,j));op=C.opts(i,j);n=8+2*(C.cl[i]==0);st=[(C.box(i,j),0)]
        while st:
            B,d=st.pop();r=next(it)
            if r[0]=='S': k=int(r[1]);l,h=B[k];c=(l+h)/2;st.append((B[:k]+((c,h),)+B[k+1:],d+1));st.append((B[:k]+((l,c),)+B[k+1:],d+1));continue
            need(r[0]=='L');z=[Q(int(x),64) for x in r[1:3]];Y=[Q(int(x),4096) for x in r[3:]];need(len(Y)==n*len(op) and min(Y)>=0 and min(z)>=0);nl+=1;dep=max(dep,d);mxy=max(mxy,max(Y));mz=max(mz,max(z))
            for k,(o,q) in enumerate(op): v,de=C.coeffs((i,o,j,q),B,z,Y[n*k:n*k+n]);x=min(v.ravel());need(x>=0,((i,o,j,q),B));x=Q(int(x),de);mn=x if mn is None else min(mn,x);nt+=1
            if nl%200==0: print(nl,'leaves',flush=True)
    need(seen==C.roots(),'roots');print('EXACT OK  a =',C.a,' 2a =',2*C.a,' 1/c in [%s,%s]'%(C.y0,C.y1),' cells',C.NC,'roots',len(seen),'leaves',nl,'Bernstein tests',nt,'depth',dep,'largest Y %.1f z %.1f smallest coefficient %.3g'%(float(mxy),float(mz),float(mn)));return True
if __name__=='__main__': main(sys.argv[1],sys.argv[2])
