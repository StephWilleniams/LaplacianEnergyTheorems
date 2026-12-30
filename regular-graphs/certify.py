# Exact (rational) certificate: LE >= lam*tau for all disjoint unions of regular graphs, any real mean degree c.
# W(k,delta)=2u-lam*min(kappa,u)-delta*max(0,L1*psi1,L2*psi2)>=0, u=delta+s; see REVIEW9 section 6.
from fractions import Fraction as Q
from functools import lru_cache
import sys
def ok(k,d,s):
    if k*(1-s)*(1-2*s)>d*(d+s)*(d+2*s): return False
    return (d+k*s)*(d+s)>=k*(1-s)**2
@lru_cache(None)
def smin_lo(k,d,den=2**24):   # largest i/den known infeasible (rigorous lower bound for s, capped at 1/2)
    if d==0: return Q(1,2)
    lo,hi=0,den//2
    if ok(k,d,Q(0)): return Q(0)
    while hi-lo>1:
        m=(lo+hi)//2
        if ok(k,d,Q(m,den)): hi=m
        else: lo=m
    return Q(lo,den)
def Wlow(k,a,b,lam,uni):      # delta in [a,b] subset of [q,q+1]; uni: k stands for all degrees >=k
    q=a.numerator//a.denominator; fa=a-q; fb=b-q
    j=k-q-1; assert j>=0
    L1=Q(1) if uni else Q(j,j+1); L2=Q(1) if uni else (Q(j-1,j) if j>=1 else Q(0)); kap=Q(1) if uni else Q(k,k+1)
    p1=(2-(2-lam)/(1-fa)) if fa<1 else Q(0)
    p2=lam/(2-fb)
    u=a+smin_lo(k,a); return 2*u-lam*min(kap,u)-b*max(Q(0),L1*p1,L2*p2)
def run(k,lam,uni,dmax,tol):
    bad=[];n=0;st=[]
    q=0
    while q<min(dmax,k):                      # cells inside [q,q+1]; need c=k-delta>0
        for i in range(8): st.append((q+Q(i,8),q+Q(i+1,8)))
        q+=1
    while st:
        a,b=st.pop();n+=1
        if Wlow(k,a,b,lam,uni)>=0: continue
        if b-a<=tol: bad.append((a,b));continue
        m=(a+b)/2; st+=[(a,m),(m,b)]
    return bad,n
if __name__=="__main__":
    lam=Q(sys.argv[1]);K0=int(sys.argv[2]);tol=Q(1,int(sys.argv[3]))
    D=lam/(2-lam);dmax=-(-D.numerator//D.denominator)
    tot=0;B={}
    for k in range(1,K0+1):
        b,n=run(k,lam,k==K0,dmax,tol);tot+=n
        if b:B[k]=b
        smin_lo.cache_clear()
    print('lam',lam,'dmax',dmax,'K0',K0,'cells',tot,'uncertified k:',len(B))
    if B:
        A=sorted(set((a,b) for v in B.values() for a,b in v));iv=[]
        for a,b in A:
            if iv and a<=iv[-1][1]: iv[-1][1]=max(iv[-1][1],b)
            else: iv.append([a,b])
        print('delta set (outer cover):',[(float(a),float(b)) for a,b in iv]);
        print({k:(len(v),float(min(v)[0]),float(max(v)[1])) for k,v in list(B.items())[:6]})
        print('uniform tail K0:', [(float(min(B[K0])[0]),float(max(B[K0])[1]))] if K0 in B else 'certified')
        for lo,hi in ((0,1.5),(1.5,4)): print('k range with delta in',lo,hi,[k for k,v in B.items() if any(lo<=float(a)<hi for a,b in v)][:1],[k for k,v in B.items() if any(lo<=float(a)<hi for a,b in v)][-1:])
