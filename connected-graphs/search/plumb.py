import numpy as np,itertools,subprocess
from util import *
def g6(A):
    n=len(A);b=[int(A[i,j]) for j in range(1,n) for i in range(j)];b+=[0]*(-len(b)%6)
    return chr(63+n)+''.join(chr(63+int(''.join(map(str,b[k:k+6])),2)) for k in range(0,len(b),6))
def canon(L):return set(subprocess.run(['nauty-labelg','-q'],input='\n'.join(L)+'\n',text=True,capture_output=True).stdout.split())
for n in (12,13,14):
    S=set();tot=0
    for l in open(f'v{n}.txt'):
        A=parse(l.split()[0]);X=np.diag(A.sum(1))-A-np.eye(n)*A.sum()/n;C=np.array(list(itertools.combinations(range(n),11)))
        Y=X[C[:,:,None],C[:,None,:]];tn=abs(np.linalg.eigvalsh(Y)).sum(1)
        for c,t in zip(C,tn):
            tot+=1
            if t<22:
                B=A[np.ix_(c,c)]
                if t<22*(1-alpha(B)/n):S.add(g6(B))
    S=canon(S);L=canon(open(f'L11_{n}.g6').read().split());print(n,'subsets',tot,'classes satisfying (1)',len(S),'missing from list',len(S-L),'list',len(L),flush=True)
