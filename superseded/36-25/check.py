#!/usr/bin/env python3
"""Exact checker for the certificate of PROOF_P1.md, section 7.  Integers only (numpy object arrays of Python ints with a common denominator).
usage: chk6.py mult.txt tree.txt      (written from the text; shares no code with gen6.cpp)"""
import sys
if not __debug__: sys.exit('Do not run with python -O: the checks are assert statements.')
import numpy as np
from fractions import Fraction as Q
from math import comb,gcd
class A:
    """array of rationals n/d, n an object array of ints, d a positive int; + - * broadcast"""
    __slots__=('n','d')
    def __init__(s,n,d=1): s.n=n;s.d=d
    def __add__(s,o):
        o=lift(o)
        if s.d==o.d: return A(s.n+o.n,s.d)
        g=gcd(s.d,o.d);return A(s.n*(o.d//g)+o.n*(s.d//g),s.d//g*o.d)
    __radd__=__add__
    def __neg__(s): return A(-s.n,s.d)
    def __sub__(s,o): return s+(-lift(o))
    def __rsub__(s,o): return lift(o)+(-s)
    def __mul__(s,o): o=lift(o);return A(s.n*o.n,s.d*o.d)
    __rmul__=__mul__
def lift(x):
    if isinstance(x,A): return x
    x=Q(x);return A(np.array(x.numerator,dtype=object),x.denominator)
def grid(l,h,D,axis):
    v=[l+(h-l)*Q(k,D) for k in range(D+1)];d=1
    for x in v: d=d*x.denominator//gcd(d,x.denominator)
    sh=[1]*6;sh[axis]=D+1;return A(np.array([int(x*d) for x in v],dtype=object).reshape(sh),d)
def bernmat(D):
    """integer matrix M and denominator r with Bernstein coefficients = (M/r) values at the D+1 equidistant nodes"""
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
        L=[l.split() for l in open(f) if l.strip()];C.a,C.cmin,C.Bm=map(Q,L[0][:3]);C.D0=int(L[0][3]);C.NC=int(L[1][0]);assert len(L)==C.NC+2 and all(len(l)==14 for l in L[2:])
        C.cl=[int(l[0]) for l in L[2:]];C.hand=[l[1]=='1' for l in L[2:]];C.re=[tuple(map(Q,l[2:6])) for l in L[2:]];C.kap,C.l0,C.l1,C.l2,C.Lam,C.b0,C.b1,C.w=[[Q(l[k]) for l in L[2:]] for k in range(6,14)]
        C.c0=2*C.a/(3*C.a-2);C.PM=(C.a+C.Bm)/(1-C.a)
    def static(C):
        a,Bm,c0=C.a,C.Bm,C.c0;assert Q(2,3)<a<1 and C.cmin>=c0 and C.D0+1<=c0 and 0<Bm;assert C.PM==3 and c0<=9
        # hypotheses of the range bounds of section 4: strips must cover [-6/5,3]; a+Bm s <= (6/5) b for y in [0,1/c0] (affine in y: both ends)
        for y in (Q(0),1/c0): assert a+Bm*(1-c0*y)<=Q(6,5)*a*(1-y)
        for k in (0,1,2):
            S=[i for i in range(C.NC) if C.cl[i]==k];pos=Q(-6,5)
            for i in S:
                l,h,x,z=C.re[i];assert l==pos and l<h and (h<=0 or l>=0) and x==0 and z>=((a+Bm)-(1-a)*l if l>=0 else a+Bm+a*h);pos=h
            assert pos>=3
        for i in range(C.NC):
            l,h,x,z=C.re[i];assert 0<=C.kap[i]<=1 and C.Lam[i]>=0 and C.w[i]>=0
            for p in (l,h):
                for m in (x,z): assert C.l0[i]+C.l1[i]*p+C.l2[i]*m>=0
            assert (C.b0[i],C.b1[i])==((0,0) if h<=0 else (0,2*Bm) if h<=Q(1,2) else (Bm,0)) and (h<=Q(1,2) or l>=Q(1,2))   # B(p)=Bm*min(1,2p)^+
            if C.hand[i]: assert h<=0 and C.cl[i]>0 and C.kap[i]==1 and C.l0[i]==C.l1[i]==C.l2[i]==C.Lam[i]==C.w[i]==0
    def side(C,i,o,p,m,y):
        a,Bm=C.a,C.Bm;pos=C.re[i][0]>=0;S={};mu,nu=(m+p,m) if pos else (m,m-p);b=a*(1-y);s=1-C.c0*y;f=1+p*y;full=C.cl[i]==2 and o==1
        dU=y if C.cl[i]==0 else C.D0*y if C.cl[i]==1 else f                                  # d y at the upper end of the class
        if full: e=f;X=y;dl=f                                                                # X = e/d
        else: d=[1,[2,C.D0][o],C.D0+1][C.cl[i]];e=lift(1);X=lift(Q(1,d));dl=d*y
        B=C.b0[i]+C.b1[i]*p;G=mu-b*p;g=G+s*(f-dl)*B;gU=G+s*(f-dU)*B
        return dict(p=p,m=m,mu=mu,nu=nu,D=mu if pos else nu,e=e,X=X,dl=dl,dU=dU,B=B,g=g,gU=gU,k=C.kap[i],l=C.l0[i]+C.l1[i]*p+C.l2[i]*m,L=C.Lam[i],w=C.w[i],s=s,leaf=C.cl[i]==0)
    def F(C,i,oi,j,oj,p,m,q,r,t,y,Y):
        """polynomial (F) of section 7.4 (all arguments arrays), Y = list of leaf multipliers"""
        u=C.side(i,oi,p,m,y);v=C.side(j,oj,q,r,y);a=C.a;s=u['s'];tt=t*(1-t);t2=t*t;T=0;DD=u['D']*v['D'];th=[0,0];k=6
        if u['L']>0: th[0]=Y[k];k+=1;assert 0<=th[0]<=u['L']
        if v['L']>0: th[1]=Y[k];k+=1;assert 0<=th[1]<=v['L']
        for z,o,h in ((u,v,th[0]),(v,u,th[1])):
            De=o['D']*o['e'];W=z['D']*z['e']                                                  # E' times D_u D_v e_u e_v
            T=T+((z['e']+z['X'])*z['g']-a*z['e']-s*(z['dl']-y)*z['e']*o['B'])*z['D']*De
            T=T+z['k']*(tt*z['e']-z['m']*z['X']*z['D'])*De
            T=T+z['l']*(t2*z['e']-o['nu']*W-o['p']*z['X']*z['D'])*De
            T=T+(h*(t2-o['nu']*z['D'])*z['e']-z['L']*C.PM*z['X']*z['D'])*De
            T=T-z['w']*z['w']*(z['mu']*z['p']*(z['mu']+z['nu'])*z['X']+z['nu']*tt*z['e'])*z['D']*De
        T=T+2*u['w']*v['w']*t2*t*DD*u['e']*v['e']
        T=T-(Y[0]+Y[2]*DD)*(u['mu']*v['mu']-t2)-(Y[1]+Y[3]*DD)*(u['nu']*v['nu']-(1-t)*(1-t))
        for z,yy in ((u,Y[4]),(v,Y[5])): T=T-yy*(a+z['dU']*s*C.Bm-z['gU'])
        if u['leaf']: T=T-Y[k]*(tt-u['mu']*u['nu'])-Y[k+1]*(u['D']*(a+s*(v['dU']-y)*C.Bm+u['m']-u['gU']-v['gU'])-tt);k+=2
        assert k==len(Y);return T
    def deg(C,i,oi,j,oj):
        f=lambda q:(4,3) if C.w[q]>0 else (3,2)
        return f(i)+f(j)+(3 if C.w[i]*C.w[j]>0 else 2,2+(C.cl[i]==2 and oi==1)+(C.cl[j]==2 and oj==1))
    def coeffs(C,key,B,Y):
        dg=C.deg(*key);g=[grid(l,h,D,k) for k,((l,h),D) in enumerate(zip(B,dg))];T=C.F(*key,*g,Y);v=np.broadcast_to(T.n,tuple(D+1 for D in dg));d=T.d
        for k,D in enumerate(dg): M,r=BM[D];v=np.moveaxis(np.tensordot(M,v,axes=(1,k)),0,k);d*=r
        return v,d
def main(mf,tf,every=1,off=0):
    C=Cert(mf);C.static();need=[(i,oi,j,oj) for i in range(C.NC) for oi in range(2 if C.cl[i] else 1) for j in range(i,C.NC) for oj in range(oi if i==j else 0,2 if C.cl[j] else 1) if not (C.hand[i] and C.hand[j]) and (C.cl[i] or C.cl[j])]
    seen=[];it=(l.split() for l in open(tf));nl=0;mn=None;dep=0;mxy=0
    for r in it:
        assert r[0]=='R';key=tuple(map(int,r[1:]));seen.append(key);i,oi,j,oj=key
        st=[((C.re[i][:2],C.re[i][2:],C.re[j][:2],C.re[j][2:],(Q(-1,2),Q(2)),(Q(0),1/C.cmin)),0)]
        while st:
            B,d=st.pop();r=next(it)
            if r[0]=='S': k=int(r[1]);l,h=B[k];c=(l+h)/2;st.append((B[:k]+((c,h),)+B[k+1:],d+1));st.append((B[:k]+((l,c),)+B[k+1:],d+1));continue
            assert r[0]=='L';Y=[Q(int(z),4096) for z in r[1:]];assert min(Y)>=0;v,q=C.coeffs(key,B,Y);z=min(v.ravel());assert z>=0,(key,B,Y);z=Q(int(z),q);mn=z if mn is None else min(mn,z);nl+=1;dep=max(dep,d);mxy=max(mxy,max(Y))
            if nl%200==0: print(nl,'leaves',flush=True)
    assert seen==need;print('EXACT OK  a =',C.a,' 2a =',2*C.a,' all c >=',C.cmin,' cells',C.NC,'roots',len(seen),'leaves',nl,'depth',dep,'largest y %.1f smallest coefficient %.3g'%(float(mxy),float(mn)))
if __name__=='__main__': main(sys.argv[1],sys.argv[2])
