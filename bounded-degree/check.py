#!/usr/bin/env python3
"""Exact checker for the certificates of PROOF_P2.md, section 5. Rational arithmetic only (fractions.Fraction); written from the text, shares no code with gen.cpp.
usage: chk.py multfile treefile"""
import sys
if not __debug__: sys.exit('Do not run with python -O: the checks are assert statements.')
import sys
from fractions import Fraction as Q
from itertools import product
from math import comb
def load(mf):
    """returns the certificate data as a dictionary"""
    L=[l.split() for l in open(mf) if l.strip()];n=int(L[0][0]);c=Q(L[0][1]);NC=int(L[1][0]);NW=int(L[1][1]) if len(L[1])>1 else 0
    th=[Q(z) for z in L[1][2:]];assert len(th)==NW and all(z>=0 for z in th) and len(L)==NC+2 and all(len(l)==18+NW for l in L[2:])
    w=[tuple(map(Q,l[18:])) for l in L[2:]];K=[[sum((x*y*z for x,y,z in zip(th,w[i],w[j])),Q(0)) for j in range(NC)] for i in range(NC)]   # K = sum_g th_g w_g w_g^T, PSD
    return dict(n=n,c=c,NC=NC,a=Q(2*n,3*n-2),b=Q(2*n-2,3*n-2),hand=[l[0]=='1' for l in L[2:]],dl=[int(l[1]) for l in L[2:]],dm=[int(l[2]) for l in L[2:]],
        rect=[tuple(map(Q,l[3:7])) for l in L[2:]],cf=[tuple(map(Q,l[7:18])) for l in L[2:]],K=K,NW=NW)
def vertex(C,i,p,m):
    """mu,nu,D,G,kappa,lambda,q,r,s of a state in cell i"""
    k0,k1,l0,l1,l2,q0,q1,q2,r0,r1,s0=C['cf'][i];pos=C['rect'][i][0]>=0;mu,nu=(m+p,m) if pos else (m,m-p)
    return mu,nu,(mu if pos else nu),mu-C['b']*p,k0+k1*p,l0+l1*p+l2*m,q0+q1*p+q2*m,r0+r1*p,s0
def F(C,i,j,d,e,p,m,r,s,ts,y):
    """the polynomial (F) of section 7 at (p,m,p',m',t), t in ts"""
    a=C['a'];mu,nu,D,G,k,l,q,f1,s1=vertex(C,i,p,m);mv,nv,Dv,H,kk,ll,qq,f2,s2=vertex(C,j,r,s);DD=D*Dv
    c0=DD*(G*(1+Q(1,d))+H*(1+Q(1,e))-2*a-k*m/d-kk*s/e-l*(nv+r/d)-ll*(nu+p/e)-q*(mv+(e-1-r)/d)-qq*(mu+(d-1-p)/e)-f1*m*(nv+r/d)-f2*s*(nu+p/e))
    w1=-p*f1*Dv;w2=-r*f2*D;c0-=w1*s1*s1+w2*s2*s2;c4=2*s1*w1+2*s2*w2                      # |p| = -p where f1 (= r of the text) is nonzero
    c1=k*Dv+kk*D;c2=l*Dv+ll*D+f1*m*Dv+f2*s*D;c3=q*Dv+qq*D
    Y1=y[0]+y[4]*DD;Y2=y[1]+y[5]*DD;c0-=Y1*mu*mv+Y2*nu*nv+y[2]*(a-G)+y[3]*(a-H)
    c5=Q(0)
    if C['NW']:                                                  # Schur-cube term
        K=C['K'];c0-=K[i][i]*mu*p*(mu+nu)*DD/d+K[j][j]*mv*r*(mv+nv)*DD/e;c1-=(K[i][i]*nu+K[j][j]*nv)*DD;c5=2*K[i][j]*DD
    return [c0+c5*t**3+c4*t+c1*t*(1-t)+(c2+Y1)*t*t+(c3+Y2)*(1-t)**2 for t in ts]
def bern(D):
    """matrix B with (Bernstein coefficients) = B (values at the D+1 equidistant nodes)"""
    A=[[Q(comb(D,k))*Q(i,D)**k*(1-Q(i,D))**(D-k) for k in range(D+1)]+[Q(i==k) for k in range(D+1)] for i in range(D+1)]
    for c in range(D+1):
        p=next(r for r in range(c,D+1) if A[r][c]);A[c],A[p]=A[p],A[c];A[c]=[x/A[c][c] for x in A[c]]
        for r in range(D+1):
            if r!=c and A[r][c]:A[r]=[x-A[r][c]*y for x,y in zip(A[r],A[c])]
    return [r[D+1:] for r in A]
def main(mf,tf):
    C=load(mf);n,c,NC,a,b,hand,dl,dm,rect,cf,K=(C[z] for z in ('n','c','NC','a','b','hand','dl','dm','rect','cf','K'))
    DEG=(4,3,4,3,3) if C['NW'] else (2,2,2,2,2);BM={D:bern(D) for D in set(DEG)}  # degree bounds of F in (p,m,p',m',t)
    assert n>=3 and n<=c<n+1 and a+2*b==2 and a*(n-1)==b*n and 0<a<1 and Q(1,2)<=b<1
    cap=lambda l,h:a-(1-b)*l if l>=0 else a+b*h                  # upper bound of m on the strip l<=p<=h (from G<a)
    # (C1) for each degree d>=2 with d-c<2 the cells with dlo<=d<=dhi tile {max(d-c,-a/b)<=p<=2, 0<=m<=cap}: strips contiguous in p, columns contiguous in m
    d=2
    while d-c<2:
        strips=[]
        for i in range(NC):
            if not dl[i]<=d<=dm[i]:continue
            l,h,x,y=rect[i];assert l<h and x<y and (l>=0 or h<=0)
            if strips and strips[-1][:2]==[l,h]:assert x==strips[-1][2];strips[-1][2]=y
            else:assert x==0;strips.append([l,h,y])
        assert strips[0][0]<=max(d-c,-a/b) and strips[-1][1]>=2 and all(s[1]==t[0] for s,t in zip(strips,strips[1:])) and all(s[2]>=cap(s[0],s[1])>=0 for s in strips)
        d+=1
    # (C2) signs of multipliers at the corners (they are affine)
    for i in range(NC):
        l,h,x,y=rect[i];k0,k1,l0,l1,l2,q0,q1,q2,r0,r1,s0=cf[i];assert 2<=dl[i]<=dm[i]
        for p in (l,h):
            assert 0<=k0+k1*p<=1 and r0+r1*p>=0
            for m in (x,y):assert l0+l1*p+l2*m>=0 and q0+q1*p+q2*m>=0
        if hand[i]:assert h<=0 and dm[i]<=n-1 and cf[i][:10]==(1,)+(0,)*9 and K[i][i]==0
        if l>=0:assert r0==r1==0
    need=set()
    for i in range(NC):
        for j in range(i,NC):
            if hand[i] and hand[j]:continue
            for d in {dl[i],dm[i]}:
                for e in {dl[j],dm[j]}:
                    need.add((i,d,j,e) if i<j or d>=e else (j,e,i,d))
    seen=set();it=(l.split() for l in open(tf));nl=0;mn=None;dep=0;ymax=0
    for r in it:
        assert r[0]=='R';i,d,j,e=map(int,r[1:]);key=(i,d,j,e);assert key not in seen;seen.add(key)
        st=[(((rect[i][:2]),(rect[i][2:]),(rect[j][:2]),(rect[j][2:]),(Q(-1,n-1),Q(2))),0)]
        while st:
            B,dd=st.pop();r=next(it)
            if r[0]=='S':
                k=int(r[1]);l,h=B[k];mid=(l+h)/2;st.append((B[:k]+((mid,h),)+B[k+1:],dd+1));st.append((B[:k]+((l,mid),)+B[k+1:],dd+1));continue
            assert r[0]=='L';y=[Q(int(z),4096) for z in r[1:]];assert len(y)==6 and min(y)>=0;dep=max(dep,dd);ymax=max(ymax,max(y))
            g=[[l+(h-l)*Q(k,D) for k in range(D+1)] for (l,h),D in zip(B,DEG)];v=[]
            for p,m,u,s in product(*g[:4]):v+=F(C,i,j,d,e,p,m,u,s,g[4],y)
            S=len(v)
            for D in DEG:                                        # grid values -> Bernstein coefficients, one variable at a time
                N=len(v);S//=D+1;M=BM[D];u=[None]*N
                for w in range(N):
                    k=(w//S)%(D+1);o=w-k*S;u[w]=sum((M[k][q]*v[o+q*S] for q in range(D+1) if M[k][q]),Q(0))
                v=u
            z=min(v);assert z>=0,(key,B,y);nl+=1;mn=z if mn is None else min(mn,z)
    assert need<=seen,need-seen
    print('EXACT OK  n',n,'c',c,'2a',2*a,'cells',NC,'roots',len(seen),'leaves',nl,'depth',dep,'max y %.1f'%float(ymax),'smallest coefficient %.2g'%float(mn))
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
