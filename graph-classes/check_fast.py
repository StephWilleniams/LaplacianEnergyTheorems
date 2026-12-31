#!/usr/bin/env python3
"""Same check as check.py (whose loading, tiling and root-coverage tests are reused), but the leaf inequalities are evaluated in pure integer arithmetic on numpy object arrays (exact, about 10 times faster).
usage: check_fast.py mult c tree [tree ...]   (several tree files may together cover the roots; each prints OK, coverage at the end)"""
import sys, numpy as np
from fractions import Fraction as Q
from math import lcm
import check
O=object
def main(mf,cs,files,log=None):
    h,C=check.load(mf); a,b,PM,PN,tl,th=h
    K=1
    for z in h[:4]: K=lcm(K,z.denominator)
    for c in C:
        for z in c[2]: K=lcm(K,z.denominator)
    H=[int(z*K) for z in h[:4]]; M=[[int(z*K) for z in c[2]] for c in C]; sign=[c[1][0]>=0 for c in C]
    need=[(i,d) for i in range(len(C)) for d in C[i][0]]; need={(need[u],need[v]) for u in range(len(need)) for v in range(u,len(need))}; seen=set(); nl=0
    BIG=(4,3,1,2,1)          # exponents of N, K, X, 256, 4096 in the common denominator
    def state(i,P,m,N,ax):   # P,m integer lists over N; returns integer arrays shaped for broadcasting
        p=np.array([x for x in P for _ in m],dtype=O).reshape(ax); mm=np.array([y for _ in P for y in m],dtype=O).reshape(ax)
        mu,nu=(mm+p,mm) if sign[i] else (mm,mm-p); g=M[i]
        return dict(p=p,m=mm,mu=mu,nu=nu,D=mu if sign[i] else nu,G=K*mu-H[1]*p,k=g[0]*N+g[1]*p,l=g[2]*N+g[3]*p+g[4]*mm,q=g[5]*N+g[6]*p+g[7]*mm,r=g[8]*N+g[9]*p,g=g)
    def half(u,v,neg,d,x,N,X,th,y,z,L):
        g=u['g']; DD=u['D']*v['D']; Dv=v['D']; m=u['m']; s,Lm,Mm,Y,Z,w=g[10:]
        c0=L(DD*w*(u['G']*x+v['G']*X-H[0]*N*X),3,2,1,0,0)-L(DD*u['k']*m*x,4,1,1,0,0)-L(DD*u['l']*(v['nu']*X+v['p']*x),4,1,1,0,0)-L(DD*u['q']*(v['mu']*X-v['p']*x),4,1,1,0,0)
        c1=L(Dv*u['k'],2,1,0,0,0); c2=-c1
        c2=c2+L(Dv*u['l'],2,1,0,0,0); q=L(Dv*u['q'],2,1,0,0,0); c0=c0+q; c1=c1-2*q; c2=c2+q
        r=u['r']; rm=L(r*Dv*m,3,1,0,0,0)
        if neg:
            c0=c0-L(r*DD*m*(v['nu']*X+v['p']*x),5,1,1,0,0)+L(r*Dv*u['p']*s*s,3,3,0,0,0); c1=c1-L(2*r*Dv*u['p']*s,3,2,0,0,0); c2=c2+rm
        else:
            c0=c0-L(r*DD*m*(v['mu']*X-v['p']*x),5,1,1,0,0)+rm+L(r*Dv*u['p']*(2*s*K-s*s),3,3,0,0,0); c1=c1-2*rm-L(2*r*Dv*u['p']*s,3,2,0,0,0); c2=c2+rm
        c0=c0-L(DD*x*(Lm*H[2]+Mm*H[3]),2,2,1,0,0)-L(DD*x*(Y*u['nu']+Z*u['mu']),3,1,1,0,0)
        c0=c0-L(DD*v['nu']*(th[0]*Lm),3,1,0,0,1)+L(Dv*(th[1]*Mm),1,1,0,0,1)-L(DD*v['mu']*(th[1]*Mm),3,1,0,0,1)
        c1=c1-2*L(Dv*(th[1]*Mm),1,1,0,0,1); c2=c2+L(Dv*(th[0]*Lm+th[1]*Mm),1,1,0,0,1)
        if d:
            t1=L(2*DD*(th[2]*Y*y),2,1,0,1,1); t2=L(2*DD*(th[3]*Z*z),2,1,0,1,1)
            c0=c0+t1-L(DD*(v['nu']+(d-1)*v['mu'])*(th[2]*Y*y*y),3,1,0,2,1)-L(DD*(v['mu']+(d-1)*v['nu'])*(th[3]*Z*z*z),3,1,0,2,1); c1=c1-t1+t2
        return c0,c1,c2
    for tf in files:
        it=(l.split() for l in open(tf)); n0=nl
        for r in it:
            assert r[0]=='R'; i,d,j,e=map(int,r[1:]); key=((i,d),(j,e)); assert key in need and key not in seen; seen.add(key)
            P,R=C[i][1],C[j][1]; st=[((P[0],P[1]),(P[2],P[3]),(R[0],R[1]),(R[2],R[3]),(tl,th))]; X=lcm(d or 1,e or 1); xu=X//d if d else 0; xv=X//e if e else 0
            while st:
                B=st.pop(); r=next(it)
                if r[0]=='S':
                    k=int(r[1]); l,u=B[k]; mid=(l+u)/2; st.append(B[:k]+((mid,u),)+B[k+1:]); st.append(B[:k]+((l,mid),)+B[k+1:]); continue
                assert r[0]=='L' and len(r)==19; y=[int(z) for z in r[1:15]]; yz=[int(z) for z in r[15:]]; assert min(y)>=0 and max(y[6:])<=4096
                N=1
                for l,u in B: N=lcm(N,l.denominator,u.denominator)
                N*=2; g=[(int(l*N),int((l+u)*N)//2,int(u*N)) for l,u in B]; t0,t1,t2=g[4]
                E5=(5,3,1,2,1); F=[N,K,X,256,4096]
                def L(z,*ex):
                    f=1
                    for q,en,ex_ in zip(F,E5,ex): f*=q**(en-ex_)
                    return z*f
                U=state(i,g[0],g[1],N,(9,1)); V=state(j,g[2],g[3],N,(1,9))
                A=half(U,V,not sign[i],d,xu,N,X,y[6:10],yz[0],yz[1],L); A2=half(V,U,not sign[j],e,xv,N,X,y[10:14],yz[2],yz[3],L)
                c0,c1,c2=(p+q for p,q in zip(A,A2)); DD=U['D']*V['D']; mm=U['mu']*V['mu']; nn=U['nu']*V['nu']
                w1=L(y[0],0,0,0,0,1)+L(DD*y[4],2,0,0,0,1); w2=L(y[1],0,0,0,0,1)+L(DD*y[5],2,0,0,0,1)
                w1n=L(mm*y[0],2,0,0,0,1)+L(DD*mm*y[4],4,0,0,0,1); w2n=L(nn*y[1],2,0,0,0,1)+L(DD*nn*y[5],4,0,0,0,1)
                c0=c0-w1n-w2n+w2-L(y[2]*(H[0]*N-U['G'])+y[3]*(H[0]*N-V['G']),1,1,0,0,1); c1=c1-2*w2; c2=c2+w1+w2
                N2=2*N*N; val=np.stack([N2*c0+2*N*t0*c1+2*t0*t0*c2,N2*c0+N*(t0+t2)*c1+2*t0*t2*c2,N2*c0+2*N*t2*c1+2*t2*t2*c2],-1).reshape(3,3,3,3,3)*16
                for ax in range(4):
                    s0,s1,s2=(val.take(q,axis=ax) for q in range(3)); val=np.stack([s0,2*s1-(s0+s2)//2,s2],ax)
                assert val.min()>=0,(key,B); nl+=1
        print('OK',tf,'leaves',nl-n0,flush=True)
        if log: open(log,'a').write('OK %s leaves %d\n'%(tf,nl-n0))
    print('roots',len(seen),'of',len(need),'leaves',nl,'COMPLETE' if seen==need else 'partial'); return seen==need
if __name__=='__main__': main(sys.argv[1],sys.argv[2],sys.argv[3:])
