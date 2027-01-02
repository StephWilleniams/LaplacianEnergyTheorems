# sample: exact-ish min over integer e of ||L_H+diag(e)-d||_* against threshold, n=11+j
import numpy as np,subprocess,sys,random
def parse(s):
    n=ord(s[0])-63;bits=[]
    for c in s[1:]:
        x=ord(c)-63;bits+=[x>>(5-i)&1 for i in range(6)]
    A=np.zeros((n,n));k=0
    for j in range(1,n):
        for i in range(j):
            A[i,j]=A[j,i]=bits[k];k+=1
    return A
def alpha(A):
    n=len(A);adj=[sum(1<<j for j in range(n) if A[i,j]) for i in range(n)]
    def r(c):
        if not c:return 0
        v=(c&-c).bit_length()-1
        return max(1+r(c&~adj[v]&~(1<<v)),r(c&~(1<<v)) if adj[v]&c else 0)
    return r((1<<n)-1)
