# own reference table: L0 from the reference star (rounded to 6 decimals), W up / cst down with interval arithmetic
import re
src=open('refcheck.py').read().split('def lo(x)')[0]
exec(src)
def hi(x): return float(mpmath.mpf(x._mpi_[1]))
def lo(x): return float(mpmath.mpf(x._mpi_[0]))
iv.prec=200
def Mills(y,n=150): # y>=4 interval: Phi(-y)/phi(y)=1/(y+1/(y+2/(y+3/...))) ; convergents alternate
    a=y; b=y+n+1   # tail lies in [y, y+(n+1)/y]
    t=y+iv.mpf([0,1])*(n+1)/y
    for k in range(n,0,-1): t=y+k/t
    return 1/t
def integ(L0,i0):
    W=[iv.mpf(0)]*K; cst=iv.mpf(0)
    for i in range(i0,K):
        if i<K-1:
            be=(L0[i+1]-L0[i])/(X[i+1]-X[i]); al=L0[i]-be*X[i]; h=I(X[i+1]-X[i])
            f0=iv.exp(I(L0[i]))*phi(I(X[i])); f1=iv.exp(I(L0[i+1]))*phi(I(X[i+1]))
            if be-X[i+1]>=4: J0=f1*Mills(I(be-X[i+1]))-f0*Mills(I(be-X[i]))
            else: J0=iv.exp(I(al+be*be/2))*(Phi(I(X[i+1]-be))-Phi(I(X[i]-be)))
            J1=I(be)*J0-(f1-f0)
            W[i]+= (I(X[i+1])*J0-J1)/h; W[i+1]+=(J1-I(X[i])*J0)/h
            cst+= I(1-al)*J0-I(be)*J1
        else:
            J0=iv.exp(I(L0[i]))*(1-Phi(I(X[i]))); W[i]+=J0; cst+=I(1-L0[i])*J0
    return W,cst
import os
def dn(x): return math.nextafter(x,-math.inf)
def up(x): return math.nextafter(x,math.inf)
o=open('myrefs.txt','w'); o.write('%d %d\n'%(K,sum(1 for l in L[1:] if l.split())))
o.write(' '.join('%s %s'%(dn(float(x)).hex(),up(float(x)).hex()) for x in X)+'\n')
md=0;mc=0;Lf=open('L0.txt','w');worst=[]
for l in L[1:]:
    p=l.split()
    if not p: continue
    ty,d,rho,n0,lam,cst=p[0],int(p[1]),float(p[2]),float(p[3]),Fr(p[4]),Fr(p[5])
    gam=[Fr(x) for x in p[6:6+K]]; Wr=[Fr(x) for x in p[6+K:]]
    T=1+rho; lf=float(lam); sg=math.sqrt(1-rho*rho+lf*lf*T*T)
    i0=0 if ty=='A' else next(i for i in range(K) if X[i]>=0); L0=[]
    for i in range(K):
        if i<i0: L0.append(Fr(0)); assert Wr[i]==0; continue
        if ty=='A':
            A=math.sqrt(1-lf*lf)*float(X[i])+lf*float(gam[i]); assert A>1e-6
            v=-float(gam[i])**2/2+d*F(A*T/sg)
        else: v=d*FN(float(X[i]),math.sqrt(T/(1-rho)),(1-rho*rho)/n0)
        L0.append(Fr(round(v*10**6),10**6)); assert L0[-1]<=0
    w,c=integ(L0,i0)
    e1=max(abs(float(Wr[i])-hi(w[i])) for i in range(i0,K)); e2=abs(lo(c)-float(cst))
    eff=lo(c)-float(cst)+sum((hi(w[i])-float(Wr[i]))*float(L0[i]) for i in range(i0,K))
    worst.append((abs(eff),eff,e1,e2,p[:5]))
    Lf.write(' '.join(p[:4])+' '+' '.join(str(int(x*10**6)) for x in L0)+'\n')
    hx=lambda x:'%s %s'%(dn(float(x)).hex(),up(float(x)).hex())
    # lam, cst as lower bound, gamma, W upper bound
    o.write(' '.join([ty,p[1],p[2],p[3],hx(lam),dn(lo(c)).hex()]+[hx(g) for g in gam]+[(up(hi(x)) if j>=i0 else 0.0).hex() for j,x in enumerate(w)])+'\n')
o.close(); worst.sort(reverse=True,key=lambda x:x[0])
print(len(worst)); print('largest effect at the reference',worst[0]); print('max dW %.2e max dcst %.2e'%(max(x[2] for x in worst),max(x[3] for x in worst)))
# F table: s grid
iv.prec=200
rows=[]; s=Fr(-200000)
def step(s):
    if s<-60: return max(Fr(1),Fr(int(-s),40)) if s<-61 else -60-s
    if s<-20: return Fr(1,20)
    if s<-6: return Fr(1,50)
    if s<8: return Fr(1,400)
    return Fr(1,20)
while s<=12:
    if -61<=s<-60: s=Fr(-60)
    x=I(s)
    if s<=-4: M=Mills(-x); r=1/M; lp=iv.log(M)-x*x/2-iv.log(2*iv.pi)/2
    else: P=Phi(x); r=phi(x)/P; lp=iv.log(P)
    b=x+r; Fv=lp+r*r/2
    rows.append([dn(lo(b)),up(hi(b)),dn(lo(Fv)),up(hi(Fv)),dn(lo(r)),up(hi(r))]); s+=step(s)
with open('myF.txt','w') as f:
    f.write('%d\n'%len(rows))
    for r in rows: f.write(' '.join(v.hex() for v in r)+'\n')
print('F rows',len(rows),'b from',rows[0][0],'to',rows[-1][1],'max width',max(max(r[1]-r[0],r[3]-r[2],r[5]-r[4]) for r in rows))
