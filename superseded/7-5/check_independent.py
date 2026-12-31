# Independent exact checker, written from PROOF75.md sections 6-8,10 only.
import json,glob,sys,random,collections
from fractions import Fraction as F
import os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates','')
a,b,e0,eta=F(7,10),F(3,10),F(21,400),F(1,2)
pp=(a+e0)/b; kap=2*pp*e0/eta
assert pp==F(301,120) and kap==F(6321,12000)
bad=collections.Counter(); slack={}
def req(c,fam,why,box):
    if not c:
        bad[fam,why]+=1
        if bad[fam,why]<4: print('FAIL',fam,why,box)
def note(f,v): slack[f]=min(slack.get(f,v),v)
def qmin(A,B,C,lo,hi):   # min of A t^2+B t+C on [lo,hi], None = infinite; returns None if -inf
    if lo is None and hi is None or lo is None or hi is None:
        if A<0: return None
        if A==0:
            if B==0: return C
            if (lo is None and B>0) or (hi is None and B<0): return None
    c=[A*t*t+B*t+C for t in (lo,hi) if t is not None]
    if A>0:
        t=-B/(2*A)
        if (lo is None or t>=lo) and (hi is None or t<=hi): c.append(A*t*t+B*t+C)
    return min(c)
def cover1(iv,lo,hi):    # closed intervals cover [lo,hi]? None=inf
    L=F(-10**9);H=F(10**9)
    f=lambda z,s:(s if z is None else z)
    iv=sorted((f(p,L),f(q,H)) for p,q in iv); lo=f(lo,L);hi=f(hi,H)
    if any(p>=q for p,q in iv): return False
    cur=lo
    for p,q in iv:
        if p>cur: return False
        cur=max(cur,q)
    return cur>=hi
def coverN(boxes,dom):   # boxes: list of [(lo,hi),...]
    if len(dom)==1: return cover1([x[0] for x in boxes],*dom[0])
    lo,hi=dom[0]
    if not cover1([x[0] for x in boxes],lo,hi): return False
    cuts=sorted({z for x in boxes for z in x[0] if z is not None}|{lo,hi})
    cuts=[z for z in cuts if lo<=z<=hi]
    for p,q in zip(cuts,cuts[1:]):
        if not coverN([x[1:] for x in boxes if x[0][0]<=p and x[0][1]>=q],dom[1:]): return False
    return True
R=lambda s: None if s is None else F(s)
# ---------- W
def Ws():
    f53=F(5,3);m=F(-1,20);H=F(1,2);T=F(1,10)
    spec={}
    for dl,x in ((m,(0,1)),(F(1,5),(0,F(9,10))),(T,(F(9,10),1))):
        spec['R1h0',dl,x]=(1,F(0),a+e0+F(1,100),F(0),F(0),F(0),F(0))
        spec['R1h1',dl,x]=(1,e0,a+F(1,25),F(0),F(0),F(0),F(0))
    for dl in (m,T):
        spec['R2h0',dl,(H,1)]=(-1,F(0),a+e0+F(3,200),F(0),F(0),F(0),F(0))
        spec['R2h1',dl,(H,1)]=(-1,e0,a+F(3,1000),F(0),F(0),F(0),F(0))
    for dl,x,w in ((F(0),(T,H),T),(F(1,8),(T,H),F(1,20)),(F(1,20),(F(1,20),T),F(1,20))):
        spec['R3s0',dl,x]=(-1,F(0),a,f53*e0,f53*e0,F(0),w)
        spec['R3s1',dl,x]=(-1,e0,a,F(0),f53*kap*e0,e0,w)
    recs=json.load(open(D+'certW.json')); seen=set(); n=0
    for r in recs:
        k=r['kind']; key=(k[0],F(k[2]),(F(r['x'][0]),F(r['x'][1])))
        req(key in spec,'W','unknown list',key)
        sg,h,C,EN,EM,hD,w=spec[key]; seen.add(key)     # parameters from the TEXT, not from the file
        req([F(z) for z in k[3:]]==[h,C,EN,EM,hD,w] and int(k[1])==sg,'W','params differ from text',k)
        th=a+key[1]; bx=[]
        for box,l1,l4 in r['boxes']:
            n+=1; x1,x2,t1,t2=map(R,box); l1=F(l1);l4=F(l4); bx.append([(x1,x2),(t1,t2)])
            l2=a-h-EN-l1-l4; l3=b+h-EM-l1/2+l4
            req(min(l1,l2,l3,l4)>=0,'W','mult<0',box)
            if sg==1: cr=l2/x2; ct=l3
            else: cr=l2+EN; ct=l3/x2+EM*(2-x2)
            q=qmin(cr+ct-th,th-2*cr,cr,t1,t2)
            req(q is not None and q>0,'W','q',box)
            v=4*(l1*(1+x1/2)+hD)*q-(C+w*x2)**2
            req(v>=0,'W','ineq '+key[0],box); note('W '+key[0],v)
        req(coverN(bx,[key[2],(None,None)]),'W','coverage',key)
    req(seen==set(spec),'W','missing lists',set(spec)-seen); print('W boxes',n,'lists',len(recs))
# ---------- A
def dlok(reg,dl,x1,x2):
    if reg=='R1': return F(-1,20)<=dl<=(F(1,5) if x2<=F(9,10) else F(1,10))
    if reg=='R2': return F(-1,20)<=dl<=F(1,10)
    return 0<=dl<=(0 if x1<F(1,20) else F(1,20) if x1<F(1,10) else F(1,8))
def As():
    tot=0
    for reg,dom in (('R1',(F(0),F(1))),('R2',(F(1,2),F(1))),('R3',(F(0),F(1,2)))):
      for n in range(1,6):
        fs=sorted(glob.glob(D+f'certA_{reg}_{n}*.json')); recs=[r for f in fs for r in json.load(open(f))]; bx=[]
        for r in recs:
            tot+=1; B=r['box']; s1,s2,x1,x2=map(F,B); dl,lam,al,psi,om=map(F,r['q']); bx.append([(s1,s2),(x1,x2)])
            fam='A '+reg
            req(0<al<1 and 0<=lam<=1 and psi>=0 and om>=0,fam,'range',B)
            req(dlok(reg,dl,x1,x2) and (reg!='R3' or (dl==0 and lam==0)),fam,'dl',B)
            j=2*lam-1; f=2/(1-al); th=a+dl
            G=lambda s:e0*e0/eta*s*(1-s)
            glo=min(G(s1),G(s2)); ghi=max([G(s1),G(s2)]+([G(F(1,2))] if s1<=F(1,2)<=s2 else []))
            E=e0*(1-s1)*(1+kap*s1)    # max of e'Lam/c
            req(kap<1,fam,'kap',B)
            req(lam*n<=3 and psi>=lam*ghi and 2*lam*ghi*n*n<=F(19,50)*al*(b-dl),fam,'charge',B)
            AA=[];CC=[];Rr=[]
            for s in (s1,s2):
              for g in (glo,ghi):
                h=s*e0; e=e0-h
                wp=b+h+j*g-psi-om; wt=a-h-j*g-wp/2+psi+om; wN=wt/n-psi-lam*f*e
                req(min(wp,wt,wN)>=0,fam,'w<0',B)
                nu=x2 if reg=='R1' else F(1)
                req(n==1 or wt/nu>=th,fam,'var',B)
                Rr.append(wN/nu+lam*f*e*(2-nu))
                CC.append(n*(a+e) if reg=='R3' else n*a-(1+j*n)*e+2*lam*n*g)
                for x in (x1,x2):
                    v=(h+g)*(1-x) if reg=='R1' else (a-b-h-g)*(1-x)
                    AA.append(b-dl*x+v+n*wp*(1+x/2))
            wM=psi-lam*f*E; req(wM>=0,fam,'wM',B)
            mu=F(1) if reg=='R1' else x2
            Q=wM/mu+lam*f*E*(2-mu); RR=min(Rr); A=min(AA); C=max(CC)
            den=RR+Q-th/n; num=4*n*n*RR*Q-th*th
            req(RR>=0 and Q>=0 and den>0 and num>0 and A>0 and C>0,fam,'pos',B)
            v=A*num/den-C*C; req(v>=0,fam,'7.2',B); note(f'A {reg} n={n}',v)
            if reg=='R3':
                req(A>=F(1,2),fam,'AA>=1/2',B); C2=C-F(20,21)*x1/s2
                if C2>0:
                    v=(A-F(1,2))*num/den-C2*C2; req(v>=0,fam,'7.3 second',B); note(f'A2 {reg} n={n}',v)
        req(coverN(bx,[(F(0),F(1)),dom]),'A '+reg,'coverage',n)
    print('A boxes',tot)
# ---------- C
zc={}
def Zb(k1,j):
    if (k1,j) in zc: return zc[k1,j]
    def ok(Z):
        A=(6-j)*Z;B=j*(1-Z)
        if A<B: return False
        L=A+B-6*(1-k1); return L>=0 and L*L>=4*A*B
    lo,hi=0,4096
    # smallest m/4096 that satisfies the text's criterion (monotone above j/6), else 1
    if j==6 or not ok(F(4095,4096)): r=F(1)
    else:
        hi=4095
        while hi-lo>1:
            m=(lo+hi)//2
            if ok(F(m,4096)): hi=m
            else: lo=m
        r=F(hi,4096); assert ok(r)
    zc[k1,j]=r; return r
def Cs():
    tot=0; D1=F(3,4)
    for reg,dom,pat in (('R1',(F(0),F(1)),'R1_*'),('R2',(F(1,2),F(1)),'R2_*'),('R3',(F(0),F(1,2)),'R3_*'),('R3lo',(F(0),F(1,2)),'R3lo_*')):
        recs=[r for f in sorted(glob.glob(D+f'certC_{pat}.json')) for r in json.load(open(f))]; bx=[]; fam='C '+reg
        for r in recs:
            tot+=1;B=r['box'];x1,x2,r1,r2,k1,k2=map(F,B); dl,psi,w4=map(F,r['q']); bx.append([(x1,x2),(r1,r2),(k1,k2)])
            W=F(11,20)+w4/2; th=a+dl; plus=reg=='R1'
            req(0<=w4<=F(3,10) and 0<=psi<=W,fam,'range',B)
            req(dlok('R3' if reg=='R3lo' else reg,dl,x1,x2) and (reg!='R3lo' or dl==0),fam,'dl',B)
            nu,mu=(x2,F(1)) if plus else (F(1),x2)
            if k1==0: req((W-psi)/nu+(psi+w4)/mu-th>=0,fam,'E2 coeff',B); ks=[k2]
            else: ks=[k1,k2]
            P=min(qmin(((W-psi)/nu+(psi+w4)/mu-th)/k, th-2*(W-psi)/nu, (W-psi)/nu+psi*(1-k)/nu, r1,r2) for k in ks)
            loss=pp*max([F(0)]+[psi*Zb(k1,j)-j*(b-w4) for j in range(1,7)])
            ex=F(0)
            if loss==0 and k1>0:
                gap=max(F(0),k1-r2,r1-k2); ex=F(3,2)*psi*gap*gap/(k2*nu)
            A1=(b-w4)*(1+x1/2)
            VA=min(b-dl*x+(0 if plus else (a-b-e0)*(1-x)) for x in (x1,x2))
            A6=VA+min((6*(b-w4)-psi)*(1+x/2) for x in (x1,x2))
            A6hi=max(b-dl*x+(0 if plus else (a-b-e0)*(1-x)) for x in (x1,x2))+max((6*(b-w4)-psi)*(1+x/2) for x in (x1,x2))
            A1hi=(b-w4)*(1+x2/2)
            G=e0 if reg in('R1','R2') else F(0)
            B6=6*P+ex; C6=6*(a+e0)-G+loss
            req(P>0 and B6>0,fam,'P>0',B)
            if reg!='R3lo':
                req(A1>0 and A6>0,fam,'A>0',B)
                v=4*A1*P-(a+e0)**2; req(v>=0,fam,'slope',B); note(fam+' slope',v)
                v=4*A6*B6-C6*C6; req(v>=0,fam,'n=6',B); note(fam+' n6',v)
                if reg=='R3':
                    c=C6-F(10,21)*x1; req(A6>F(1,2) and c>=0,fam,'A6>1/2',B)
                    v=4*(A6-F(1,2))*B6-c*c; req(v>=0,fam,'deficit',B); note(fam+' def',v)
            else:
                # safest reading: monotonicity condition with the LARGEST A over the box, value with the smallest
                if not(P>=D1**2*A1hi and B6>=D1**2*A6hi): bad['R3lo','(info) monotone cond. fails with max A over x']+=1
                req(P>=D1**2*A1 and B6>=D1**2*A6,fam,'mono',B)
                v=D1*A1+P/D1-(a+e0); req(v>=0,fam,'slope',B); note(fam+' slope',v)
                v=D1*A6+B6/D1-C6; req(v>=0,fam,'n=6',B); note(fam+' n6',v)
                v=D1*(A6-F(1,2))+B6/D1-(C6-F(20,21)*x1); req(v>=0,fam,'deficit',B); note(fam+' def',v)
        print(reg,len(recs)); req(coverN(bx,[dom,(F(0),F(5,2)),(F(0),F(1))]),fam,'coverage','')
    print('C boxes',tot)
if __name__=='__main__':
    Ws();As();Cs()
    print('violations:',dict(bad))
    for k,v in slack.items(): print('min slack %-14s %.3e'%(k,float(v)))
