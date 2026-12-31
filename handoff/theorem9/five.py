from drive import *
ms=lambda j,d:[.35] if d>1 and j!=4 else []
K5=dict(classes=c5,msplit=ms,Y=True,hand=4,blo=.64,bhi=.64,bx=Q(16,25),nm=13,nt=49,DM=.02)
if __name__=='__main__':
  for qq in (10000,100000):
    for c0,c1,m in (('5','5.001',60000),('4.999','5',60000)):
        t0=time.time();print(c0,c1,attempt(Q(c0),Q(c1),'try/five',ml=m,verbose=1,tol=1e-5,reps=6,q=qq,**K5),round(time.time()-t0,1),flush=True)
