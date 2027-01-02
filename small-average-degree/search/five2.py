from five import *
al=lambda j:[(d,d) for d in range(1,j+1)]
K=dict(K5);K['classes']=al
for c0,c1 in (('5','5.005'),('4.99','5'),('5','5.01'),('4.98','5')):
    t0=time.time();print(c0,c1,attempt(Q(c0),Q(c1),'try/f_%s_%s'%(c0,c1),ml=60000,verbose=1,tol=1e-5,reps=10,q=20000,**K),round(time.time()-t0,1),flush=True)
