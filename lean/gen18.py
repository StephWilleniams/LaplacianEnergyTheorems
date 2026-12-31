# finds rational R' = J/3 + al v v^T with trace < 12 and X+R' PSD, X = L-6I; prints an integer LDL^T certificate
from fractions import Fraction as Q
import numpy as np
from math import lcm
def adj(u,v):
    r=lambda u,v:(u<6 and v<6) or (6<=u<12 and v>=12) or (u,v) in((6,7),(12,13),(0,8))
    return u!=v and (r(u,v) or r(v,u))
n=18;A=[[int(adj(i,j)) for j in range(n)] for i in range(n)];d=[sum(r) for r in A]
L=[[d[i]*(i==j)-A[i][j] for j in range(n)] for i in range(n)]
w,U=np.linalg.eigh(np.array(L,float));print(w,sum(abs(w-6)))
v=U[:,1];v=v/max(abs(v));print(v)
for S in range(8,200):
    z=[round(x*S) for x in v]
    s=sum(z)
    if s: continue
    nz=sum(x*x for x in z)
    for tr in (Q(59,10),Q(119,20),Q(599,100)):
        al=tr/nz
        M=[[Q(L[i][j])-6*(i==j)+Q(1,3)+al*z[i]*z[j] for j in range(n)] for i in range(n)]
        if np.linalg.eigvalsh(np.array(M,float)).min()>-1e-12:
            # LDL
            R=[r[:] for r in M];ok=True;rows=[]
            for k in range(n):
                if R[k][k]<0: ok=False;break
                if R[k][k]==0:
                    ok=all(x==0 for x in R[k]); 
                    if not ok: break
                    continue
                row=[x/R[k][k] for x in R[k]];D=R[k][k];rows.append((D,row))
                R=[[R[i][j]-D*row[i]*row[j] for j in range(n)] for i in range(n)]
            if ok and all(x==0 for r in R for x in r):
                print(S,z,tr,al,len(rows));m=1
                ints=[]
                for D,row in rows:
                    q=1
                    for x in row:q=lcm(q,x.denominator)
                    ints.append((D/q/q,[int(x*q) for x in row]))
                dd=lcm(*[D.denominator for D,_ in ints],3,al.denominator)
                print('den',dd);print('al',al*dd);print([int(D*dd) for D,_ in ints]);print([r for _,r in ints]);raise SystemExit
