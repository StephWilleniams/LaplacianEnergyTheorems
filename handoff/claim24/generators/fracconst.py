"""Certificates for the fractional-part theorem with other constants (EdgeC.lean etc.), made from fractional-part/certificates-other-constants.
usage: fracconst.py strip outfile seconds       (strip 0..8; restartable; appends one line per pair of states)
       fracconst.py write strip W               (writes the Lean files FracC/D<i>, R<i><q>, S<i>)"""
import sys,os,time
os.environ['OMP_NUM_THREADS']='1'
sys.path.insert(0,'/home/claude/laplacianenergytheorems/fractional-part')
from fractions import Fraction as Q
from math import floor,ceil
import numpy as np
import check as K
FN=['0.82_0.34375_0.375','0.82_0.375_0.40625','0.75_0.46875_0.5','0.75_0.5_0.53125','0.75_0.53125_0.5625','0.75_0.5625_0.59375','0.75_0.59375_0.625','0.75_0.625_0.65625','0.75_0.65625_0.671875']
STR=[tuple(Q(x) for x in f.split('_')[1:]) for f in FN]
EX=int(os.environ.get('EX','0'));U=int(os.environ.get("U","256"));V=int(os.environ.get("V","1024"))
def pw(vals,M,x):
    n=len(vals)-1;h=M/n;j=min(max(floor(x/h),0),n-1);return vals[j]+(vals[j+1]-vals[j])*(x-j*h)/h
def cells(i):
    C=K.load('/home/claude/laplacianenergytheorems/fractional-part/certificates-other-constants/st_%s.txt'%FN[i]);out=[]
    for k in range(3):
        M=C['M'][k];s=sorted({Q(j,C['NK']-1) for j in range(C['NK'])}|{Q(j,C['NW']-1) for j in range(C['NW'])})
        e=[round(x*M*U) for x in s];e[-1]=ceil(M*U)
        for cl in range(2):
            for x0,x1 in zip(e,e[1:]):
                a,b=Q(x0,U),Q(x1,U)
                def rd(vals,lo=None,hi=None):
                    # rounded affine function close to the piecewise affine one on [a,b]
                    f0,f1=pw(vals,M,min(a,M)),pw(vals,M,min(b,M))
                    if EX:
                        e=(b-a)/8;g0,g1=pw(vals,M,a+e),pw(vals,M,b-e);sl=(g1-g0)/(b-a-2*e);f0=g0-sl*e;f1=g1+sl*e
                    c1=round((f1-f0)/(b-a)*V);mid=(a+b)/2;c0=round((f0+f1)/2*V-c1*mid)
                    while True:
                        l=-10**9 if lo is None else ceil(lo*V-min(c1*a,c1*b));h=10**9 if hi is None else floor(hi*V-max(c1*a,c1*b))
                        if l<=h: c0=min(max(c0,l),h);break
                        c1-=1 if c1>0 else -1
                    return c0,c1
                f=C['mult'][k,cl];ka=rd(f[0],0,1);la=rd(f[1],0);r=[rd(x,0) for x in f[2:]];w=[rd(x) for x in C['w'][k,cl]]
                out.append(dict(k=k,cl=cl,x0=x0,x1=x1,ka=ka,la=la,r=r,w=w))
    return C,out
def fr(c): return (Q(c[0],V),Q(c[1],V))
A=K.add;S_=K.sc;M_=K.mul;con=K.con
def state(C,c,inv):
    a,b=C['a'],C['b'];k=c['k'];m=K.var(0);L=lambda z:A(con(z[0]),S_(z[1],m))
    p=A(con(k),S_(-1,K.PHI));ap=p if k else S_(-1,p);mu=A(m,p) if k else m;nu=m if k else A(m,ap);D=A(m,ap);G=A(m,S_(1-b if k else b,ap))
    ka=L(fr(c['ka']));la=L(fr(c['la']));r=[L(fr(x)) for x in c['r']];wa=[fr(x) for x in c['w']]
    Kuu=A(con(sum(x*x for x,y in wa)),S_(2*sum(x*y for x,y in wa),m),S_(sum(y*y for x,y in wa),M_(m,m)))
    al=M_(A(S_(1+inv,G),con(-a)),D);al=A(al,M_(ka,A(K.TT,S_(-inv,M_(m,D)))),M_(la,K.T2));rs=A(*r) if r else {}
    be=S_(-1,M_(A(la,M_(rs,m)),D))
    if r:
        al=A(al,M_(M_(rs,m),K.T2))
        for s,x in zip(K.S,r): al=A(al,M_(M_(x,ap),A(S_(2*s,K.T),con(-s*s))))
    al=A(al,S_(-1,M_(M_(Kuu,D),A(S_(inv,M_(M_(mu,p),A(mu,nu))),M_(nu,K.TT)))))
    return dict(al=al,be=be,D=D,nu=nu,mu=mu,p=p,G=G,wa=wa,cell=(Q(c['x0'],U),Q(c['x1'],U)),inv=inv,k=k)
INV={0:[Q(1,2)],1:[Q(1,3),Q(0)]}
# ---- float search
from scipy.optimize import linprog
DEG=K.DEG
from math import comb
def ftens(ps,box):
    B=np.zeros((5,)+tuple(x+1 for x in DEG))
    for i,p in enumerate(ps):
        for e,c in p.items(): B[(i,)+e]=float(c)
    for ax in range(4):
        n=DEG[ax];lo,hi=map(float,box[ax]);h=hi-lo;R=np.zeros((n+1,n+1))
        for j in range(n+1):
            for r in range(j+1):
                c=comb(j,r)*lo**(j-r)*h**r
                for i in range(r,n+1): R[i,j]+=c*comb(i,r)/comb(n,r)
        B=np.moveaxis(np.tensordot(R,B,axes=(1,ax+1)),0,ax+1)
    return B
SP={}
def smat(n):
    if n not in SP: SP[n]=(np.array([[comb(i,j)/2**i if j<=i else 0 for j in range(n+1)] for i in range(n+1)]),np.array([[comb(n-i,j-i)/2**(n-i) if j>=i else 0 for j in range(n+1)] for i in range(n+1)]))
    return SP[n]
def fsplit(B,ax):
    L,R=smat(DEG[ax]);return tuple(np.moveaxis(np.tensordot(X,B,axes=(1,ax+1)),0,ax+1) for X in(L,R))
YU=V
def lpt(B,margin):
    """multipliers y >= 0 (units 1/YU) with F - sum y g >= margin, or None and the combination"""
    f0=B[0].ravel();G=B[1:].reshape(4,-1).T
    if f0.min()>margin: return (0,0,0,0),None
    nr=np.abs(G).max(0);nr[nr==0]=1;G=G/nr
    idx=set(np.argsort(f0)[:25])|set(np.argsort(-G[:,0])[:3])|set(np.argsort(-G[:,1])[:3])
    y=None
    for it in range(14):
        I=sorted(idx);r=linprog([1e-7]*4+[-1],A_ub=np.hstack([G[I],np.ones((len(I),1))]),b_ub=f0[I],bounds=[(0,2000)]*4+[(None,.3)],method='highs')
        if r.status!=0: return None,f0
        y=r.x[:4];val=f0-G@y
        if val.min()>=r.x[4]-1e-9 or r.x[4]<margin: break
        idx|=set(np.argsort(val)[:15])
    cb=f0-G@y
    if cb.min()>margin:
        for q in (4,16,64,256,1024):          # coarsest rounding that works
            yy=np.round(y/nr*q)/q
            if (f0-(G*nr)@yy).min()>margin: return tuple(int(round(v*YU)) for v in yy),None
    return None,cb
def solve(ps,box,limit=3000):
    nd=[0]
    def rec(B,d):
        nd[0]+=1
        if nd[0]>limit or d>40: return None
        y,cb=lpt(B,1e-7)
        if y is not None: return ('L',)+y
        cb=cb.reshape(B[0].shape);sco=[np.abs(np.diff(cb,axis=ax)).max(axis=ax).mean()*cb.shape[ax] for ax in range(4)]
        ax=int(np.argmax(sco));l,r=fsplit(B,ax);a=rec(l,d+1)
        if a is None: return None
        b=rec(r,d+1)
        return None if b is None else ('S',ax,a,b)
    t=rec(ftens(ps,box),0);return t,nd[0]
def ser(t): return 'L %d %d %d %d'%t[1:] if t[0]=='L' else 'S %d '%t[1]+ser(t[2])+' '+ser(t[3])
if __name__=='__main__' and sys.argv[1]=='write': exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'fracconst_write.py')).read());sys.exit()
if __name__=='__main__':
    i=int(sys.argv[1]);out=sys.argv[2];T0=time.time();bud=float(sys.argv[3]);C,cs=cells(i)
    print('side',K.side(C));g=lambda p:(1-C['b'])*p if p>=0 else -C['b']*p
    for k in range(3):
        assert all(Q(max(c['x1'] for c in cs if c['k']==k),U)>=C['a']-g(k-f) for f in STR[i]);assert min(c['x0'] for c in cs if c['k']==k)==0
    ss=[(j,state(C,c,inv)) for j,c in enumerate(cs) for inv in INV[c['cl']]]
    done=set();fails=0
    if os.path.exists(out): done={tuple(map(int,l.split()[:2])) for l in open(out) if l.endswith('\n')}
    fo=open(out,'a');n=len(done);lv=0
    for a in range(len(ss)):
        for b in range(a,len(ss)):
            if (a,b) in done: continue
            if time.time()-T0>bud: print('time',n);sys.exit(1)
            u,v=ss[a][1],ss[b][1];t,nd=solve(K.pair(C,u,v),[STR[i],u['cell'],v['cell'],(Q(-2),Q(2))])
            fo.write(f'{a} {b} {nd} '+(ser(t) if t else 'FAIL')+'\n');fo.flush();n+=1;lv+=nd;fails+=t is None
    print('finished',n,'nodes',lv,'fails',fails)
