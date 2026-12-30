#!/usr/bin/env python3
"""Independent exact verifier for the certificates of the theorem LE(G) >= (7/5) tau(G).  Only the standard library; all arithmetic in Fractions.
Written from PROOF75.md, sections 6-8 and 10, not from the generators.  Two things are checked for every certificate file:
 (1) the boxes cover the stated parameter domain;  (2) on every box the stated inequality holds for all parameter values in the box."""
from fractions import Fraction as Q
import json, glob, sys, math, os
if not __debug__: sys.exit('Do not run with python -O: the checks are assert statements.')
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates'))
a,b,e0,eta=Q(7,10),Q(3,10),Q(21,400),Q(1,2)
pplus=(a+e0)/b; kap=2*pplus*e0/eta
assert pplus==Q(301,120) and kap==Q(6321,12000)
def q_(s): return None if s is None else Q(s)
# ---------- covering test: region is a product of intervals (None = infinite end)
def lt(u,v,loU,loV):  # helper unused
    return u<v
INF=Q(10**9)
def covered(region,boxes):
    stack=[(region,boxes)]
    while stack:
        reg,bs=stack.pop()
        bs=[B for B in bs if all(B[i][0]<reg[i][1] and reg[i][0]<B[i][1] for i in range(len(reg)))]
        if not bs: return False
        hit=False; cut=None
        for B in bs:
            if all(B[i][0]<=reg[i][0] and reg[i][1]<=B[i][1] for i in range(len(reg))): hit=True; break
        if hit: continue
        B=bs[len(bs)//2]
        best=None
        for i in range(len(reg)):
            for z in B[i]:
                if reg[i][0]<z<reg[i][1]:
                    key=min(z-reg[i][0],reg[i][1]-z)/(reg[i][1]-reg[i][0])
                    if best is None or key>best[0]: best=(key,i,z)
        if best is None: return False
        _,i,z=best
        r1=list(reg); r2=list(reg); r1[i]=(reg[i][0],z); r2[i]=(z,reg[i][1]); stack+= [(tuple(r1),bs),(tuple(r2),bs)]
    return True
def minquad(A,B,C,lo,hi):
    "min of A t^2+B t+C on [lo,hi], +-INF allowed"
    ev=lambda t:(A*t+B)*t+C
    if lo<=-INF or hi>=INF:
        assert A>=0
        if A==0:
            assert (B>=0 if hi>=INF else True) and (B<=0 if lo<=-INF else True)
            return ev(lo) if lo>-INF else ev(hi)
        t0=-B/(2*A); t0=max(t0,lo) if lo>-INF else t0; t0=min(t0,hi) if hi<INF else t0
        return ev(t0)
    m=min(ev(lo),ev(hi))
    if A>0 and lo<-B/(2*A)<hi: m=ev(-B/(2*A))
    return m
# ---------- section 6: negative neighbours
def verify_W(fn):
    data=json.load(open(fn)); done={}
    for rec in data:
        name,sgn,dl,h,C,EN,EM,hD,wx=rec["kind"]; sgn=int(sgn); dl,h,C,EN,EM,hD,wx=map(Q,(dl,h,C,EN,EM,hD,wx))
        X=tuple(map(Q,rec["x"])); f=Q(5,3)
        # the meaning of each record is fixed here, from the statement of Lemmas W1, W2
        want={"R1h0":(1,Q(0),a+e0+Q(1,100),0,0,0,0),"R1h1":(1,e0,a+Q(1,25),0,0,0,0),"R2h0":(-1,Q(0),a+e0+Q(3,200),0,0,0,0),"R2h1":(-1,e0,a+Q(3,1000),0,0,0,0),
              "R3s0":(-1,Q(0),a,e0*f,e0*f,0,Q(1,10) if dl==0 else Q(1,20)),"R3s1":(-1,e0,a,0,e0*f*kap,e0,Q(1,10) if dl==0 else Q(1,20))}[name]
        assert (sgn,h,C,EN,EM,hD,wx)==want
        bl=[]
        for bx,l1,l4 in rec["boxes"]:
            x1,x2=Q(bx[0]),Q(bx[1]); t1=-INF if bx[2] is None else Q(bx[2]); t2=INF if bx[3] is None else Q(bx[3]); l1,l4=Q(l1),Q(l4)
            l2=(a-h-EN)-l1-l4; l3=(b+h-EM)-l1/2+l4
            assert l1>=0 and l2>=0 and l3>=0 and l4>=0 and x2>0
            inv_nu=1/x2 if sgn==1 else Q(1); inv_mu=Q(1) if sgn==1 else 1/x2
            cN=l2*inv_nu+EN*1; cM=l3*inv_mu+EM*(2-x2)       # EN,EM nonzero only for sgn=-1, where nu^=1, mu^=x<=x2
            # cN (1-t)^2 + cM t^2 + theta t(1-t)
            th=a+dl; mq=minquad(cN+cM-th,th-2*cN,cN,t1,t2); assert mq>0
            assert 4*(l1*(1+x1/2)+hD)*mq>=(C+wx*x2)**2
            bl.append(((x1,x2),(t1,t2)))
        assert covered((X,(-INF,INF)),bl), "cover"
        done[(name,dl)]=X; print("  W",name,"dl=%s"%dl,"x in [%s,%s]"%X,len(bl),"boxes ok")
    need={("R1h0",Q(-1,20)):(0,1),("R1h1",Q(-1,20)):(0,1),("R1h0",Q(1,5)):(0,Q(9,10)),("R1h1",Q(1,5)):(0,Q(9,10)),("R1h0",Q(1,10)):(Q(9,10),1),("R1h1",Q(1,10)):(Q(9,10),1),
          ("R2h0",Q(-1,20)):(Q(1,2),1),("R2h1",Q(-1,20)):(Q(1,2),1),("R2h0",Q(1,10)):(Q(1,2),1),("R2h1",Q(1,10)):(Q(1,2),1),
          ("R3s0",Q(0)):(Q(1,10),Q(1,2)),("R3s1",Q(0)):(Q(1,10),Q(1,2)),("R3s0",Q(1,8)):(Q(1,10),Q(1,2)),("R3s1",Q(1,8)):(Q(1,10),Q(1,2)),
          ("R3s0",Q(1,20)):(Q(1,20),Q(1,10)),("R3s1",Q(1,20)):(Q(1,20),Q(1,10))}
    assert {k:tuple(map(Q,v)) for k,v in need.items()}==done
# ---------- section 7: 1<=n<=5
def rng(vals): return min(vals),max(vals)
def verify_A(reg,n,files,X):
    boxes=[]
    for fn in files:
        for rec in json.load(open(fn)):
            s1,s2,x1,x2=map(Q,rec["box"]); dl,lam,al,psi,om=map(Q,rec["q"]); boxes.append(((s1,s2),(x1,x2)))
            assert 0<=s1<s2<=1 and 0<=x1<x2<=1
            assert dl>=-Q(1,20) and dl<=(Q(1,5) if reg=="R1" and x2<=Q(9,10) else Q(1,10)) if reg!="R3" else dl==0
            assert 0<=lam<=1 and 0<al<1 and psi>=0 and om>=0 and lam*n<=3 and (reg!="R3" or lam==0)
            th=a+dl; f=2/(1-al)
            sg=[s1*(1-s1),s2*(1-s2)]+([Q(1,4)] if s1<=Q(1,2)<=s2 else []); g1,g2=min(sg)*e0*e0/eta,max(sg)*e0*e0/eta     # gamma range
            j=2*lam-1; jg1,jg2=rng([j*g1,j*g2])                                                                      # j*gamma range
            # eps' Lam' = e0(1-s)(1+kap s): concave, range
            E=lambda s:e0*(1-s)*(1+kap*s); top=(kap-1)/(2*kap); assert top<0        # so decreasing on [0,1]
            E1,E2=E(s2),E(s1)
            wphi=min(b+e0*s-psi-om for s in (s1,s2))+jg1
            wtr=min(a-b/2+Q(3,2)*(psi+om)-Q(3,2)*e0*s for s in (s1,s2))-Q(3,2)*jg2
            wM=psi-lam*f*E2
            wN=min((a-b/2+Q(3,2)*(psi+om)-Q(3,2)*e0*s)/n-psi-lam*f*e0*(1-s) for s in (s1,s2))-Q(3,2)*jg2/n
            assert min(wphi,wtr,wM,wN)>=0 and psi>=lam*g2
            if reg=="R1": assert lam==0 or 2*lam*g2*n*n<=Q(19,50)*al*(b-dl)
            if reg=="R2": assert lam==0 or 2*lam*g2*n*n<=Q(19,50)*al*(b-dl)
            if reg=="R1":
                R=wN/x2+lam*f*e0*(1-s2)*(2-x2); Z=psi
                V=lambda s,x:b-dl*x+e0*s*(1-x); vg=lambda x:(1-x)
            else:
                R=wtr/n-psi; Z=wM/x2+lam*f*E1*(2-x2)
                V=lambda s,x:b-dl*x+(a-b-e0*s)*(1-x); vg=lambda x:-(1-x)
            assert R>=0 and Z>=0
            if n>=2: assert (wtr/x2 if reg=="R1" else wtr)>=th
            # A = V + gamma*vg + n wphi (1+x/2): linear in gamma for fixed (s,x); bilinear in (s,x) for fixed gamma
            A=min(V(s,x)+n*(b+e0*s-psi-om)*(1+x/2)+g*(vg(x)+n*j*(1+x/2)) for s in (s1,s2) for x in (x1,x2) for g in (g1,g2))
            # C : n a - eps' + n gamma - j n (eps'-gamma)   (R1,R2);  n(a+eps') (R3)
            if reg!="R3": C=max(n*a-(1+j*n)*e0*(1-s)+g*n*(1+j) for s in (s1,s2) for g in (g1,g2))
            else: C=n*(a+e0*(1-s1))
            den=R+Z-th/n; num=4*n*n*R*Z-th*th
            assert den>0 and num>0 and A>0 and C>0 and A*num>=C*C*den
            if reg=="R3":
                C2=C-Q(20,21)*x1/s2
                assert A>=Q(1,2)          # needed for all D, also when C2<=0 (adviser's point 2c)
                assert C2<=0 or (A-Q(1,2))*num>=C2*C2*den
    assert covered(((Q(0),Q(1)),X),boxes),"cover"
    print("  A",reg,"n=%d"%n,len(boxes),"boxes ok")
# ---------- section 8: n>=6
KG=[Q(0),Q(1,10),Q(1,4),Q(2,5),Q(11,20),Q(7,10),Q(39,50),Q(21,25),Q(9,10),Q(19,20),Q(1)]
def zbound(k,j):
    "a rational Z such that any j of the zeta_u sum to <= Z whenever kappa>=k (n>=6)"
    if j>=6: return Q(1)
    phi=math.asin(math.sqrt(1-float(k)))+math.asin(math.sqrt(j/6))
    if phi>=math.pi/2-1e-9: return Q(1)
    Z=Q(math.ceil((math.sin(phi)**2+2e-6)*10**6),10**6)
    if Z>=1: return Q(1)
    u=(6-j)*Z; v=j*(1-Z); L=u+v-6*(1-k); assert u>=v and L>=0 and L*L>=4*u*v
    return Z
ZT={k:[zbound(k,j) for j in range(1,7)] for k in KG}
def verify_C(reg,files,X):
    boxes=[]
    for fn in files:
        for rec in json.load(open(fn)):
            x1,x2,r1,r2,k1,k2=map(Q,rec["box"]); dl,psi,w4=map(Q,rec["q"]); boxes.append(((x1,x2),(r1,r2),(k1,k2)))
            W=Q(11,20)+w4/2; th=a+dl; assert 0<=psi<=W and 0<=w4<=b
            lim={"R1":Q(1,5) if x2<=Q(9,10) else Q(1,10),"R2":Q(1,10),"R3":Q(1,8) if x1>=Q(1,10) else Q(1,20) if x1>=Q(1,20) else Q(0),"R3lo":Q(0)}[reg]
            assert dl<=lim and dl>=(-Q(1,20) if reg in("R1","R2") else 0)
            iv=1/x2 if reg=="R1" else Q(1); im=Q(1) if reg=="R1" else 1/x2
            def P(k,lo,hi,onek):      # quadratic in rho with E2=rho^2/k, (1-kappa)=onek
                return minquad(((W-psi)*iv+(psi+w4)*im-th)/k, th-2*(W-psi)*iv, (W-psi)*iv+psi*iv*onek, lo,hi)
            if k1>0: p=min(P(k1,r1,r2,1-k1),P(k2,r1,r2,1-k2))
            else:
                assert (W-psi)*iv+(psi+w4)*im-th>=0; p=P(k2,r1,r2,1-k2)
            fl=max(z for z in KG if z<=k1); loss=max([Q(0)]+[psi*ZT[fl][j-1]-j*(b-w4) for j in range(1,7)])
            ex=Q(0)
            if loss==0 and k1>0:
                gap=max(k1-r2,r1-k2,Q(0)); ex=Q(3,2)*psi*iv*gap*gap/k2
            assert p>0
            VA=min(b-dl*x+(0 if reg=="R1" else (a-b-e0)*(1-x)) for x in (x1,x2))
            c6=6*(b-w4)-psi; A6=VA+min(c6*(1+x/2) for x in (x1,x2)); A1=(b-w4)*(1+x1/2); B6=6*p+ex
            C6=6*(a+e0)-(e0 if reg in("R1","R2") else 0)+loss*pplus
            if reg!="R3lo":
                assert 4*A1*p>=(a+e0)**2 and A6>0 and 4*A6*B6>=C6*C6
                if reg=="R3": C7=C6-Q(10,21)*x1; assert C7>0 and A6>Q(1,2) and 4*(A6-Q(1,2))*B6>=C7*C7
            else:
                D=Q(3,4); assert p>=D*D*A1 and D*A1+p/D>=a+e0 and B6>=D*D*A6 and D*A6+B6/D>=C6 and D*(A6-Q(1,2))+B6/D>=C6-Q(20,21)*x1
    # split the covering test along x to keep it fast
    cuts=sorted({z for B in boxes for z in B[0]}); cuts=[z for z in cuts if X[0]<=z<=X[1]]; assert cuts[0]==X[0] and cuts[-1]==X[1]
    for u,v in zip(cuts[:-1],cuts[1:]):
        sub=[B for B in boxes if B[0][0]<=u and v<=B[0][1]]
        assert covered(((u,v),(Q(0),Q(5,2)),(Q(0),Q(1))),sub),"cover"
    print("  C",reg,len(boxes),"boxes ok")
if __name__=="__main__":
    print("negative neighbours (Lemmas W1, W2)"); verify_W("certW.json")
    print("blocks 1<=n<=5")
    for n in range(1,6):
        verify_A("R1",n,sorted(glob.glob("certA_R1_%d*.json"%n)),(Q(0),Q(1)))
        verify_A("R2",n,["certA_R2_%d.json"%n],(Q(1,2),Q(1)))
        verify_A("R3",n,["certA_R3_%d.json"%n],(Q(0),Q(1,2)))
    print("blocks n>=6")
    verify_C("R1",sorted(glob.glob("certC_R1_*.json")),(Q(0),Q(1)))
    verify_C("R2",["certC_R2_a.json"],(Q(1,2),Q(1)))
    verify_C("R3",["certC_R3_a.json","certC_R3_a2.json","certC_R3_b.json"],(Q(0),Q(1,2)))
    verify_C("R3lo",["certC_R3lo_a.json"],(Q(0),Q(1,2)))
    print("ALL CERTIFICATES VERIFIED")
