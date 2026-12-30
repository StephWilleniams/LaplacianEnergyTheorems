# Exact rational re-check of my4.tree (c given), python Fractions only; sqrt rounded outward by isqrt. Written from MC.md.
import sys
from fractions import Fraction as F
from math import isqrt
c=int(sys.argv[1]);fn=sys.argv[2];part=int(sys.argv[3]) if len(sys.argv)>3 else 0;npart=int(sys.argv[4]) if len(sys.argv)>4 else 1
a=F(2*c,3*c-2);b=F(2*(c-1),3*c-2)
th,A0,B0=(F(7,10),F(1,5),F(6,25)) if c==4 else (F(3,5),F(19,100),F(23,100))
r=F(3,50);KQ=A0/-B0*-1;CAP=F(c,c-1)
def mul(x,y):
    p=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]);return min(p),max(p)
def add(*z):return sum(x[0] for x in z),sum(x[1] for x in z)
def sc(k,x):return (k*x[0],k*x[1]) if k>=0 else (k*x[1],k*x[0])
def sq(x):
    p=x[0]**2,x[1]**2;return (F(0) if x[0]<0<x[1] else min(p)),max(p)
Q=1<<80
def su(x): return F(isqrt((x.numerator*Q*Q)//x.denominator)+1,Q)
def lamf(p):return max(F(0),A0+B0*p)
def E0(x,s,d,y1,y2):
    # returns gamma,beta,alpha of F(x0,t)
    q,m,qv,mv=x
    mu,nu,p=(m+q,m,q) if s[0]==0 else (m,m+q,-q); mw,nw,pw=(mv+qv,mv,qv) if s[1]==0 else (mv,mv+qv,-qv)
    D,Dw=max(mu,nu),max(mw,nw);k,kw=1/(1+th*m),1/(1+th*mv);l,lw=lamf(p),lamf(pw)
    G,Gw=mu-b*p,mw-b*pw
    C=G*(1+F(1,d[0]))+Gw*(1+F(1,d[1]))-2*a-k*m/d[0]-kw*mv/d[1]-l*(nw+pw/d[0])-lw*(nu+p/d[1])
    K=k/D+kw/Dw;L=l/D+lw/Dw
    return C-y1*mu*mw-y2*nu*nw+y2, K-2*y2, L-K+y1+y2
def grads(q,m,qv,mv,s,sv,d,dv,T,tt,t2,y1,y2):
    D=add(q,m);iD=(1/D[1],1/D[0]);iD2=sq(iD)
    k=(1/(1+th*m[1]),1/(1+th*m[0]));k2=sq(k)
    p=q if s==0 else sc(-1,q);pv=qv if sv==0 else sc(-1,qv)
    lam=(lamf(p[0]),lamf(p[1]));lamv=(lamf(pv[0]),lamf(pv[1]))
    lo,hi=A0+B0*p[0],A0+B0*p[1]; dl=(B0 if lo>=0 else F(0), F(0) if hi<=0 else B0)
    if s==1:dl=sc(-1,dl)
    muv=add(mv,qv) if sv==0 else mv;nuv=mv if sv==0 else add(mv,qv)
    g=(1-b) if s==0 else b;e=1+F(1,d)
    gm=add((e,e),sc(-F(1,d),k2),sc(-1,lamv),sc(-1,mul(tt,add(sc(th,mul(k2,iD)),mul(k,iD2)))),sc(-1,mul(t2,mul(lam,iD2))),sc(-y1,muv),sc(-y2,nuv))
    gq=add((g*e,g*e),sc(-1,mul(dl,add(nuv,sc(F(1,d),pv)))),sc(-1,mul(tt,mul(k,iD2))),mul(t2,add(mul(dl,iD),sc(-1,mul(lam,iD2)))))
    gq=add(gq,sc(-F(1,dv),lamv),sc(-y1,muv)) if s==0 else add(gq,sc(-(1-F(1,dv)),lamv),sc(-y2,nuv))
    return gq,gm
def trange(B,s,h4a):
    mu=B[1][1]+(B[0][1] if s[0]==0 else 0);nu=B[1][1]+(B[0][1] if s[0]==1 else 0)
    mw=B[3][1]+(B[2][1] if s[1]==0 else 0);nw=B[3][1]+(B[2][1] if s[1]==1 else 0)
    S,R=su(mu*mw),su(nu*nw);lo,hi=max(-S,1-R,B[4][0]),min(S,1+R,B[4][1])
    if h4a:lo=max(lo,F(0))
    return lo,hi
def leafB(B,s,d,h4a,y1,y2):
    lo,hi=trange(B,s,h4a)
    if lo>hi:return True
    T=(lo,hi);t2=sq(T);h=F(1,2);z=sq((lo-h,hi-h));tt=(F(1,4)-z[1],F(1,4)-z[0])
    assert y1>=0 and y2>=0
    if B[0][0]+B[1][0]<=0 or B[2][0]+B[3][0]<=0:return False
    g=grads(B[0],B[1],B[2],B[3],s[0],s[1],d[0],d[1],T,tt,t2,y1,y2)+grads(B[2],B[3],B[0],B[1],s[1],s[0],d[1],d[0],T,tt,t2,y1,y2)
    x=[];L=F(0)
    for i in range(4):
        l,u=B[i]
        if g[i][0]>=0:x.append(l)
        elif g[i][1]<=0:x.append(u)
        else:x.append((l+u)/2);L+=(u-l)/2*max(-g[i][0],g[i][1])
    C,be,al=E0(x,s,d,y1,y2)
    f=lambda t:C+t*(be+al*t)
    m=min(f(lo),f(hi))
    if al>0:
        t0=-be/(2*al)
        if lo<t0<hi:m=f(t0)
    return m-L>=0
def main():
    it=(l.split() for l in open(fn));cnt={'B':0,'I':0,'H':0};roots={};idx=0
    for w in it:
        assert w[0]=='R'
        du,dv,s1,s2,z1,z2=map(int,w[1:7]);v=[F(float.fromhex(z)) for z in w[7:]]
        d=(du,dv);s=(s1,s2);B0x=[(v[2*i],v[2*i+1]) for i in range(4)]+[(F(-4),F(4))]
        roots.setdefault((d,s),[]).append(B0x[:4])
        z=[s[i]==1 and B0x[2*i][0]>=KQ and d[i]<=c-1 for i in (0,1)];h4a=z[0] and z[1]
        st=[B0x]
        while st:
            B=st.pop();w=next(it);idx+=1
            if w[0]=='S':
                k=int(w[1]);m=F(float.fromhex(w[2]));assert B[k][0]<=m<=B[k][1]
                X=list(B);Y=list(B);X[k]=(B[k][0],m);Y[k]=(m,B[k][1]);st+=[X,Y];continue
            cnt[w[0]]+=1
            if idx%npart!=part:continue
            if w[0]=='B':assert leafB(B,s,d,h4a,F(float.fromhex(w[1])),F(float.fromhex(w[2]))),(B,s,d)
            elif w[0]=='I':
                g=[(1-b) if e==0 else b for e in s];lo,hi=trange(B,s,h4a)
                assert B[1][0]+g[0]*B[0][0]>=a or B[3][0]+g[1]*B[2][0]>=a or lo>hi,(B,s,d)
            else:assert h4a and d==(c-1,c-1) and B[1][1]<=r and B[3][1]<=r and B[0][1]<=1+F(1,10**9) and B[2][1]<=1+F(1,10**9)
    # root coverage: for each (du<=dv), signs: union of root boxes contains required region
    for du in range(2,c+2):
        for dv in range(du,c+2):
            for s in ((0,0),(0,1),(1,0),(1,1)):
                rng=[]
                for e,dd in zip(s,(du,dv)):
                    rng.append((F(max(0,dd-c)),F(2)) if e==0 else (F(0),min(CAP,F(c-dd))))
                if rng[0][0]>rng[0][1] or rng[1][0]>rng[1][1]:continue
                if (s[0]==1 and du>c-1) or (s[1]==1 and dv>c-1):continue  # d=c, '-': only p=0, covered by '+'
                need=[rng[0],(F(0),a),rng[1],(F(0),a)]
                R=roots[((du,dv),s)]
                cuts=[sorted({need[i][0],need[i][1]}|{x for Bx in R for x in Bx[i] if need[i][0]<x<need[i][1]}) for i in range(4)]
                import itertools
                for cell in itertools.product(*[list(zip(q,q[1:])) for q in cuts]):
                    assert any(all(Bx[i][0]<=cell[i][0] and cell[i][1]<=Bx[i][1] for i in range(4)) for Bx in R),(du,dv,s,cell)
    print('EXACT OK',c,cnt,'part',part,npart)
main()
