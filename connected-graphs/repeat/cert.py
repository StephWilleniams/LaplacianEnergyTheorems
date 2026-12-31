# exact rational certificates f(H) >= 22(1-alpha/TN)+? for sampled graphs that phase1 discarded: U rational symmetric zero diagonal, I-U and I+U PSD by exact LDL^T, tr(UA) >= T
import sys,random,subprocess,numpy as np
from fractions import Fraction as Fr
TN=15
def parse(s):
    n=ord(s[0])-63;A=np.zeros((n,n),int);b=[(ord(c)-63)>>(5-i)&1 for c in s[1:] for i in range(6)];k=0
    for j in range(n):
        for i in range(j):A[i,j]=A[j,i]=b[k];k+=1
    return A
def key(A):return sum(int(A[i,j])<<(j*(j-1)//2+i) for j in range(11) for i in range(j))
def alpha(A):
    nb=[sum(1<<j for j in range(11) if A[i,j]) for i in range(11)];al=[0]*2048
    for S in range(1,2048):
        x=S.bit_length()-1;R=S^(1<<x);al[S]=max(al[R],1+al[R&~nb[x]])
    return al[2047]
def psd(M):
    M=[r[:] for r in M];n=len(M)
    for k in range(n):
        if M[k][k]<=0:return False
        for i in range(k+1,n):
            f=M[i][k]/M[k][k]
            for j in range(k+1,n):M[i][j]-=f*M[k][j]
    return True
def search(A,T,iters=6000):
    n=11;dg=A.sum(1);best=-1;bU=None
    for w in (.65-.04*dg.mean()-.13*dg,np.zeros(n)):
        for t in range(iters):
            ep=max(.5*.997**t,1e-4);l,Q=np.linalg.eigh(A-np.diag(w));U=(Q*(l/np.sqrt(l*l+ep*ep)))@Q.T;u=np.diag(U).copy()
            v=(U*A).sum()/(1+abs(u).max())
            if v>best:best=v;bU=(U-np.diag(u))/(1+abs(u).max())
            if best>T+.004:return best,bU
            w=w+max(.998**t,.003)*u
    return best,bU
def cert(A,T): # T Fraction
    b,U=search(A,float(T));q=10**7
    if b<float(T):return b,False
    n=11;R=[[Fr(int(round(U[min(i,j),max(i,j)]*(1-1e-5)*q)),q) if i!=j else Fr(0) for j in range(n)] for i in range(n)]
    tr=sum(R[i][j] for i in range(n) for j in range(n) if A[i,j])
    ok=tr>=T and psd([[Fr(int(i==j))-R[i][j] for j in range(n)] for i in range(n)]) and psd([[Fr(int(i==j))+R[i][j] for j in range(n)] for i in range(n)])
    return b,ok
if __name__=='__main__':
    seed,parts,per=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]);rnd=random.Random(seed);ok=bad=0;mn=9;seen=0;hist=[]
    for r in rnd.sample(range(2000),parts):
        kept=set(np.fromfile(f'/home/claude/s3/l11/r{r:04d}.bin',dtype=np.uint64).tolist());res=[];n=0
        p=subprocess.Popen(['nauty-geng','11',f'{r}/2000','-q'],stdout=subprocess.PIPE,text=True)
        L=p.communicate()[0].split();rnd.shuffle(L);seen+=len(L)
        for s in L:
            if n>=per:break
            A=parse(s)
            if key(A) in kept:continue
            n+=1;T=Fr(22)*(1-Fr(alpha(A),TN));b,o=cert(A,T);mn=min(mn,b-float(T))
            if o:ok+=1
            else:bad+=1;print('UNCERTIFIED',r,s,b,float(T),flush=True)
    print(f'seed {seed} parts {parts} graphs in parts {seen}: discarded graphs sampled {ok+bad}, exact certificates {ok}, failures {bad}, least reached excess {mn:.4f}')
