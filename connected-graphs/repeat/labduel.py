# labduel.py n < g6 lines (graphs in one list and not in the other): long dual/primal optimisation of g(H) in double.
import sys,numpy as np
from cert import parse
def al(A):
    k=len(A);nb=[sum(1<<j for j in range(k) if A[i,j]) for i in range(k)]
    def r(c):
        if not c:return 0
        v=(c&-c).bit_length()-1;return max(1+r(c&~nb[v]&~(1<<v)),r(c&~(1<<v)) if nb[v]&c else 0)
    return r((1<<k)-1)
def solve(A,n,T,iters=3000):
    k=len(A);j=n-k;Y=j*(j-1)/2;D=A.sum(1);m=D.sum()/2;LH=np.diag(D)-A;lo=-1;hi=1e9
    for st in(0,1):
        e=np.clip(j/2+.85*(D.mean()-D),0,j) if st==0 else np.zeros(k);y=Y/2 if st==0 else 0.
        for t in range(iters):
            d=2/n*(m+e.sum()+y);l,Q=np.linalg.eigh(LH+np.diag(e-d));hi=min(hi,abs(l).sum());ep=max(.4*.997**t,1e-4)
            U=(Q*(l/np.sqrt(l*l+ep*ep)))@Q.T;u=np.diag(U);tt=2/n*u.sum();g=u-tt
            lo=max(lo,(U*LH).sum()-tt*m+np.minimum(0,j*g).sum()+min(0,-tt*Y))
            if lo>=T+1e-9 or hi<T:return lo,hi
            s=max(.8*.998**t,.003);e=np.clip(e-s*g,0,j);y=min(Y,max(0,y+4*s*tt))
    return lo,hi
n=int(sys.argv[1]);ok=bad=und=0
for s in sys.stdin.read().split():
    A=parse(s);T=2*len(A)*(1-al(A)/n);lo,hi=solve(A,n,T)
    if lo>=T:ok+=1
    elif hi<T:bad+=1;print('PASSES (1)-test, was discarded:',s,hi,T)
    else:und+=1;print('undecided',s,lo,hi,T)
print('n',n,'certified discard',ok,'wrong discard',bad,'undecided',und)
