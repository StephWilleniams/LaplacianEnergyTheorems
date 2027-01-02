# rigorous version of Lemma 5.1 finite check. ||Y||_* >= tr(Y S)/||S||_op, S rational symmetric; ||S||_op^2=||S^2||<=1+||S^2-I||_F. Y affine in delta => bound on whole delta-interval from its ends, exact.
import numpy as np, itertools
from fractions import Fraction as F
DEN=10**6
def run(name,A,pats,target,steps):   # target(delta) affine: need norm >= target
    n=len(A); worst=None; cnt=0
    for z in pats:
        for i in range(steps):
            a,b=F(i,steps),F(i+1,steps)
            best=None
            for mid in (float(a+b)/2,float(a),float(b)):
                Y=mid*np.eye(n)+np.diag(z)-A; w,V=np.linalg.eigh(Y); S=np.rint(((V*np.sign(w))@V.T)*DEN).astype(np.int64); S=(np.triu(S)+np.triu(S,1).T)
                So=S.astype(object); R=So.dot(So)-DEN*DEN*np.eye(n,dtype=object).astype(object)
                fr2=sum(int(v)**2 for v in R.ravel())  # ||S^2-I||_F^2 * DEN^4
                import math
                eps=F(math.isqrt(fr2)+1,DEN**2); nb=1+eps  # ||S|| <= sqrt(1+eps) <= 1+eps
                tr0=F(int(sum(int(z[u])*int(S[u,u]) for u in range(n))-sum(int(S[u,v]) for u in range(n) for v in range(n) if A[u,v])),DEN); trS=F(int(np.trace(So)),DEN)
                m=min((tr0+d*trS)/nb-target(d) for d in (a,b))
                if best is None or m>best: best=m
            cnt+=1
            if worst is None or best<worst: worst=best
    print(name,'patterns',len(pats),'intervals',cnt,'exact lower margin',float(worst)); assert worst>0
def cyc(n): 
    A=np.zeros((n,n),int)
    for i in range(n): A[i,(i+1)%n]=A[(i+1)%n,i]=1
    return A
def orb(n,maps,nz):
    S=set();
    for z in itertools.product((0,1),repeat=n):
        if nz and not any(z): continue
        S.add(min(tuple(z[i] for i in m) for m in maps))
    return sorted(S)
for n in (5,7):
    mp=[[(s*i+k)%n for i in range(n)] for s in (1,-1) for k in range(n)]
    run('C%d'%n,cyc(n),orb(n,mp,True),lambda d,n=n:F(n+1),40)
run('C7 z=0',cyc(7),[(0,)*7],lambda d:F(8),40)
P=np.diag([1]*7,1)+np.diag([1]*7,-1)
run('P8',P,orb(8,[list(range(8)),list(range(7,-1,-1))],False),lambda d:9-d,40)
