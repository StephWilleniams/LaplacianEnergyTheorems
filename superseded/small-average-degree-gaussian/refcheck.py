import sys; sys.path.insert(0,'.')
from gauss import *
from fractions import Fraction as Fr
import mpmath, math
from scipy.special import log_ndtr
from scipy.optimize import brentq
iv.prec=160
L=open('parameters.txt').read().split('\n')
X=[Fr(x) for x in L[0].split()[1:]]; K=len(X)
def F(b):
    s=brentq(lambda s:s+math.exp(-s*s/2-log_ndtr(s))/math.sqrt(2*math.pi)-b,-60 if b<.03 else -40,b+1e-9,xtol=1e-14)
    r=math.exp(-s*s/2-log_ndtr(s))/math.sqrt(2*math.pi); return log_ndtr(s)+r*r/2
def FN(x,g,k):
    lo,hi=x*g+1e-9,x*g+20
    # F'(b)=k(b-xg); F' = r(s)
    def d(b):
        s=brentq(lambda s:s+math.exp(-s*s/2-log_ndtr(s))/math.sqrt(2*math.pi)-b,-40,b+1e-9,xtol=1e-14)
        return b-s-k*(b-x*g)
    lo=max(lo,.03)
    b=brentq(d,lo,hi,xtol=1e-12); return F(b)-k*(b-x*g)**2/2
def integ(L0,i0):
    W=[iv.mpf(0)]*K; cst=iv.mpf(0); s2p=iv.sqrt(2*iv.pi)
    for i in range(i0,K):
        if i<K-1:
            be=(L0[i+1]-L0[i])/(X[i+1]-X[i]); al=L0[i]-be*X[i]
            x0,x1=I(X[i]-be),I(X[i+1]-be); pre=iv.exp(I(al+be*be/2))
            J0=pre*(Phi(x1)-Phi(x0)); J1=I(be)*J0-pre*(phi(x1)-phi(x0)); h=I(X[i+1]-X[i])
            W[i]+= (I(X[i+1])*J0-J1)/h; W[i+1]+=(J1-I(X[i])*J0)/h
            cst+= I(1-al)*J0-I(be)*J1
        else:
            J0=iv.exp(I(L0[i]))*(1-Phi(I(X[i]))); W[i]+=J0; cst+=I(1-L0[i])*J0
    return W,cst
def lo(x): return float(mpmath.mpf(x._mpi_[0]))
def mid(x): return float(mpmath.mpf(x.mid._mpi_[0]))
import numpy as np
def recover(L0,W,i0):
    x=[Fr(v) for v in L0]; Wt=np.array([float(v) for v in W])
    for it in range(4):
        w,c=integ(x,i0); r=np.array([lo(I(W[i])-w[i]) for i in range(K)])-5e-13
        if it==3: break
        J=np.zeros((K,K)); h=Fr(1,10**7)
        for col in range(3):
            y=[v+(h if i%3==col and i>=i0 else 0) for i,v in enumerate(x)]
            wy,_=integ(y,i0)
            for i in range(i0,K):
                for j in (i-1,i,i+1):
                    if i0<=j<K and j%3==col: J[i,j]=lo(wy[i]-w[i])*1e7
        d=np.linalg.solve(J[i0:,i0:],r[i0:])
        for i in range(i0,K): x[i]+=Fr(float(d[i-i0])).limit_denominator(10**12)
    x=[Fr(round(v*10**6),10**6) for v in x]
    w,c=integ(x,i0); return x,w,c
used=0; out=open('L0.txt','w')
bad=0;n=0;mx=0
for l in L[1:]:
    p=l.split()
    if not p: continue
    n+=1
    ty,d,rho,n0,lam,cst=p[0],int(p[1]),float(p[2]),float(p[3]),Fr(p[4]),Fr(p[5])
    gam=[Fr(x) for x in p[6:6+K]]; W=[Fr(x) for x in p[6+K:]]
    T=1+rho; lf=float(lam)
    if ty=='A' and lf>0 and p[4]!='0.98':
        q=(1-rho)/(1+rho); e=max(d-1,.5); m=min((.64,1,1.5625,.4096,2.44140625),key=lambda m:abs(m-lf*lf/q*e)); l2=math.sqrt(m*q/e)
        if abs(l2-lf)<2e-6: lf=l2
        else: print('lambda?',p[1:5],lf*lf/q*e)
    sg=math.sqrt(1-rho*rho+lf*lf*T*T)
    i0=0 if ty=='A' else next(i for i in range(K) if X[i]>=0)
    L0=[]
    for i in range(K):
        if i<i0: L0.append(Fr(0)); assert W[i]==0; continue
        if ty=='A':
            A=math.sqrt(1-lf*lf)*float(X[i])+lf*float(gam[i]); assert A>1e-6
            v=-float(gam[i])**2/2+d*F(A*T/sg)
        else: v=d*FN(float(X[i]),math.sqrt(T/(1-rho)),(1-rho*rho)/n0)
        L0.append(Fr(round(v*10**6),10**6)); assert L0[-1]<=0
    ok=None
    w,c=integ(L0,i0)
    dw=[lo(I(W[i])-w[i]) for i in range(i0,K)]; dc=lo(c-I(cst))
    if min(dw)<0 or dc<0:
        if used>=0: print(ty,p[1:5],'direct dW %.1e dc %.1e'%(min(dw),dc),flush=True)
        try: L0,w,c=recover(L0,W,i0); used+=1
        except Exception as e: print('newton failed')
        assert all(x<=0 for x in L0)
        dw=[lo(I(W[i])-w[i]) for i in range(i0,K)]; dc=lo(c-I(cst))
    out.write(l.split()[0]+' '+' '.join(p[1:4])+' '+' '.join(str(int(x*10**6)) for x in L0)+'\n')
    mx=max(mx,max(dw),dc)
    if min(dw)<0 or dc<0:
        bad+=1; print(ty,p[1:5],'min dW %.2e dc %.2e'%(min(dw),dc),flush=True)
print('L0 recovered by Newton',used); print('refs',n,'fail',bad,'max slack',mx)
