from fractions import Fraction as Q
from lpc import *
import math,subprocess
def rnd(x,q): return Q(round(x*q),q)
def write(L,name,q=1000,qd=10000,cl=None,ch=None,bx=None):
    x=L.x;nC=len(L.cells);v=x[:8*nC].reshape(nC,8)
    b=bx if bx is not None else rnd(x[L.ib],q);Dl=[rnd(z,qd) for z in x[L.iDl:L.ib]];Dm=max(Dl);cl=Q(str(cl if cl is not None else round(L.cl,6)));ch=Q(str(ch if ch is not None else round(L.ch,6)))
    F=lambda z:str(z)
    o=[f'{cl} {ch} {b} {Dm} {Q(str(L.sr))}',f'{len(L.U)} '+' '.join(f'{j} {d}' for j,d in zip(L.U,Dl))]
    ths=[(iv,rnd(z,q)) for iv,z in zip(L.iv,x[L.iT:L.iDl]) if rnd(z,q)>0]
    o.append(f'{len(ths)}'); o+=[f'{t} '+' '.join('1' if iv[0]<=j<=iv[1] else '0' for j in L.U) for iv,t in ths]
    rows=[]
    a=Q(4,5)
    for cid,(c,r) in enumerate(zip(L.cells,v)):
        j,d1,d2,m0,m1=c
        # exact needed upper end
        h=lambda cc:(1-b)*(j-cc) if j>cc else b*(cc-j)
        M=max(a+d2*Dm-(j-d2)*Dl[L.U.index(j)]-h(cc) for cc in (cl,ch))
        last=not any(e[0]==j and e[1]==d1 and e[3]>m0+1e-9 for e in L.cells)
        if m0==0 and M<=0: continue
        M0=rnd(m0,500)
        if M0>=M and M0>0: continue
        M1=Q(math.ceil(M*500),500) if last else rnd(m1,500)
        f=lambda lo,hi,up=None:(lo+(hi-lo)*0,)
        out=[]
        for k,(nlo,nhi) in enumerate(((0,1),(0,None),(0,None),(0,None))):
            A,B=r[2*k],r[2*k+1]; s=(B-A)/(m1-m0); A=A+s*(float(M0)-m0)
            s=rnd(s,q);A=rnd(A,q) # value at M0
            e=A+s*(M1-M0)
            if e<0: s=Q(math.ceil(-A/(M1-M0)*q),q); 
            if nhi is not None and A+s*(M1-M0)>nhi: s=Q(math.floor((nhi-A)/(M1-M0)*q),q)
            out+=[A-s*M0,s]
        rows.append(f'{int(L.hand==j)} {j} {d1} {d2} {M0} {M1} '+' '.join(map(F,out)))
    o.append(str(len(rows)));o+=rows
    open(name,'w').write('\n'.join(o)+'\n')
def failpoint(L,o):
    import re
    q=re.findall(r'\((\d+) j(\d+) d(\d+)\)-\((\d+) j(\d+) d(\d+)\)[^\n]*FAIL\n\s*at c (\S+)\.\.(\S+) mu (\S+)\.\.(\S+) mv (\S+)\.\.(\S+) t (\S+)\.\.(\S+)',o)
    if not q: return None
    R=[failpoint1(L,z) for z in q];R=[r for r in R if r is not None]
    return np.vstack(R) if R else None
def failpoint1(L,q):
    ju,du,jv,dv=int(q[1]),int(q[2]),int(q[4]),int(q[5]); z=list(map(float,q[6:]));mid=[(z[i]+z[i+1])/2 for i in (0,2,4,6)]
    def find(j,d,m):
        for i,(ci,jj,dd,x0,x1) in enumerate(L.st):
            if jj==j and dd==d and x0-1e-3<=m<=x1+1e-3: return i
    P=[]
    for c in (mid[0],L.cl,L.ch):
        u,v=find(ju,du,mid[1]),find(jv,dv,mid[2])
        if u is None or v is None: return None
        m1,m2=mid[1],mid[2]
        for e in [0]+[1e-6*1.5**i for i in range(24)]:
         m1,m2=mid[1]+e,mid[2]+e
         X=[m1+max(ju-c,0),m1+max(c-ju,0),m2+max(jv-c,0),m2+max(c-jv,0)];s1=math.sqrt(X[0]*X[2]);s2=math.sqrt(X[1]*X[3]);lo,hi=max(-s1,1-s2),min(s1,1+s2)
         if lo<=hi: break
        if lo>hi: return None
        mid[3]=min(max(mid[3],lo),hi)
        if u>v: u,v,m1,m2=v,u,m2,m1
        k=[i for i in range(len(L.pi)) if L.pi[i]==u and L.pj[i]==v][0]; P.append((k,c,m1,m2,mid[3]))
        break
    return np.array(P)
def gen(name,ml=100000,*w): 
    r=subprocess.run(['./geny',name+'.txt',name+'.tree',str(ml),*map(str,w)],capture_output=True,text=True);return r.stdout
c3=lambda j:[(1,1),(2,2),(3,j)] if j>2 else [(1,1),(2,2)][:j]
if __name__=='__main__':
    import os;os.makedirs('try',exist_ok=True)
    for cl,ch in ((4.8,4.85),(5.3,5.35)):
        for S in (False,True):
            L=C(cl,ch,classes=c3,S=S);r=L.solve();write(L,'try/x.txt');t0=time.time();print(cl,ch,S,round(r,4));print(gen('try/x',30000)[-1500:],round(time.time()-t0,1),flush=True)
