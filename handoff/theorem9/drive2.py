from drive import *
ms=lambda j,d:[.35] if d>1 else []
c4=lambda j:[(1,1),(2,2),(3,j-1),(j,j)] if j>3 else [(d,d) for d in range(1,j+1)]
def run2(lo,hi,tag,widths=('1/5','1/10','3/50','1/25','1/50','1/100','1/200')):
    c=Q(lo);hi=Q(hi);f=open('d2_%s.log'%tag,'a');w=0;tot=0;nm='try/D'+tag
    while c<hi:
        ok=False;n=int(c)+1
        for lev,kw in enumerate((dict(classes=c3),dict(classes=c4),dict(classes=c5,msplit=ms))):
            for i in range(max(0,w-1) if lev==0 else len(widths)-3,len(widths)):
                ch=min(c+Q(widths[i]),hi,Q(n)); t0=time.time()
                nl,r=attempt(c,ch,nm,ml=4000 if lev==0 else 12000,Y=True,reps=3 if i<len(widths)-1 else 6,**kw)
                if nl:
                    o='certY/y_%s_%s'%(float(c),float(ch))
                    for e in ('.txt','.tree'): shutil.copy(nm+e,o+e)
                    print(o,'level',lev,'margin %.4f leaves %d %.0fs'%(r,nl,time.time()-t0),file=f,flush=True);tot+=nl;c=ch;w=i if lev==0 else len(widths)-1;ok=True;break
            if ok: break
        if not ok: print('FAIL at',float(c),'margin %.5f'%r,file=f,flush=True);c+=Q(1,200)
    print('done',lo,hi,tot,file=f,flush=True)
if __name__=='__main__':
    tag=sys.argv[1]
    for x in sys.argv[2:]: run2(*x.split(':'),tag)
