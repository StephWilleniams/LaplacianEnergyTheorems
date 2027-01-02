import sys,numpy as np
L=np.fromfile(sys.argv[1],dtype=np.uint64);o=open(sys.argv[2],'w')
# bit index j(j-1)/2+i equals graph6 order
buf=[]
sh=[np.uint64(i) for i in range(55)]
c=np.full((len(L),11),63,dtype=np.uint8);c[:,0]=63+11
for k in range(55):c[:,1+k//6]+=(((L>>sh[k])&np.uint64(1)).astype(np.uint8)<<(5-k%6))
c=np.concatenate([c,np.full((len(L),1),10,dtype=np.uint8)],1);o.close();c.tofile(sys.argv[2])
