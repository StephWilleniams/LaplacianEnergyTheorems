from drive import *
import sys
f=open('mapA.txt','w')
for c in np.round(np.arange(4.76,16.0,.02),3):
    if abs(c-round(c))<1e-9: c=c+1e-4
    r=[]
    for kw in ({},dict(Y=True)):
        L=C(c,c+1e-4,nc=1,classes=c3,DM=.02,nm=9,nt=33,**kw);q=L.solve(tol=5e-5,maxit=40);r+=[q if q is not None else -9,L.x[L.ib] if q is not None else 0]
    print('%.4f KRR\'S %.5f b%.4f | +Y %.5f b%.4f'%(c,*r),file=f,flush=True)
