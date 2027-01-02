import sys,os,shutil,subprocess
from wr import *
from fractions import Fraction as Q
c5=lambda j:[(1,1),(2,2),(3,3),(4,j-1),(j,j)] if j>4 else [(d,d) for d in range(1,j+1)]
LAST={}
def attempt(cl,ch,name,ml=6000,q=10000,reps=14,bx=None,W=(1,.1),verbose=0,tol=5e-5,mit=60,**kw):
    k=dict(classes=c3,DM=.02);k.update(kw)
    L=C(float(cl),float(ch),**k);r=L.solve(tol=tol,maxit=mit);pts=[]
    if r is not None and r>-.004 and bx is None:
        k['blo']=max(.55,L.x[L.ib]-.003);k['bhi']=L.x[L.ib]+.003;k['DM']=min(.02,1.3*max(L.x[L.iDl:L.ib])+.0005)
        L=C(float(cl),float(ch),**k);r=L.solve(tol=tol,maxit=mit)
    for rep in range(reps):
        if r is None or r<=1e-4: return None,(r if r is not None else -9)
        write(L,name+'.txt',q=q,qd=100000,cl=cl,ch=ch,bx=bx);o=gen(name,ml,*W);LAST['L']=L
        if verbose: print('   rep',rep,'margin %.5f'%r,o.count('FAIL\n'),o.strip().split('\n')[-1][-90:],flush=True)
        if o.strip().endswith('OK'): return int(o.split('leaves')[-1].split()[0]),r
        P=failpoint(L,o)
        if P is None: return None,r
        pts.append(P); r=L.solve(tol=tol,maxit=mit,extra=np.vstack(pts))
    return None,r
def run(lo,hi,widths,log,minw):
    c=Q(lo);hi=Q(hi);f=open(log,'a');w=0;tot=0
    while c<hi:
        ok=False
        n=int(c)+1
        for i in range(max(0,w-1),len(widths)):
            ch=min(c+Q(widths[i]),hi,Q(n)); 
            nl,r=attempt(c,ch,'try/d%s'%log[:3])
            if nl:
                nm='cert/e_%s_%s'%(str(float(c)),str(float(ch)))
                for e in ('.txt','.tree'): shutil.copy('try/d%s'%log[:3]+e,nm+e)
                print(nm,'margin %.4f leaves %d'%(r,nl),file=f,flush=True);tot+=nl;c=ch;w=i;ok=True;break
        if not ok:
            print('FAIL at',float(c),'margin %.5f'%r,file=f,flush=True);c+=Q(minw);w=len(widths)-1
    print('done',tot,file=f,flush=True)
if __name__=='__main__':
    run(sys.argv[1],sys.argv[2],['1/10','3/50','1/25','1/40','1/80','1/200'],sys.argv[3],'1/50')
