# side conditions in exact rational arithmetic: coverage, (K2), own condition, union of slices
import sys,glob,math
from fractions import Fraction as Fr
def parse(f):
    L=[l.split() for l in open(f) if l.strip()]; hyb=f.split('/')[-1][0]=='h'
    h=L[0]; cl,ch,a,b=Fr(h[0]),Fr(h[1]),Fr(h[2]),Fr(int(h[3]),10**4); Lam=Fr(int(h[4]),10**4) if hyb else None
    nt=int(L[1][0]); th=L[2:2+nt]; nc=int(L[2+nt][0]); cells=[]
    for r in L[3+nt:]:
        if hyb: cells.append((int(r[0]),int(r[1]),int(r[2]),Fr(r[3]),Fr(r[4])))
        else: cells.append((int(r[0]),int(r[0]),int(r[0]),Fr(r[1]),Fr(r[2])))
    assert len(cells)==nc and len(th)==nt; return hyb,cl,ch,a,b,Lam,cells
def covers(iv,top):
    x=Fr(0)
    for lo,hi in sorted(iv):
        if lo>x: return False
        x=max(x,hi)
    return x>=top
def sqrt_ge(x2,y): return y<=0 or x2>=y*y   # sqrt(x2)>=y
def check(f):
    hyb,cl,ch,a,b,Lam,cells=parse(f); assert a==Fr(4,5) and 0<b<1
    if hyb:
        n=math.floor(cl); assert n<cl<ch<n+1
        g=lambda p:(1-b)*p if p>=0 else -b*p
        # sup over slice of a-g(j-c): g convex, min at 0 not inside (j-c no sign change) -> ends
        room=lambda j:max(a-g(j-cl),a-g(j-ch))
        J=[j for j in range(0,n+40) if room(j)>0]
        for j in J:
            if j<2: continue
            for d in range(2,j+1):
                if not covers([(lo,hi) for (jj,d1,d2,lo,hi) in cells if jj==j and d1<=d<=d2],room(j)): return 'coverage fails j=%d d=%d'%(j,d)
        for ju in J:
            for jv in J:
                if ju<1 or jv<1: continue
                S=lambda c:ju+jv-2*c
                one=all(S(c)>=a+b*S(c) for c in (cl,ch))
                two=all(sqrt_ge(1+Fr(ju-jv,2)**2,a+b*S(c)-S(c)/2) for c in (cl,ch))
                if not(one or two): return 'K2 fails %d %d'%(ju,jv)
        return 'side-OK J=%s'%[j for j in J if j>=2]
    # star: M_j from cells; own: mu-a-bp>=0 for j>=1,m>=M_j
    M={}
    for j in {c[0] for c in cells}:
        top=max(c[4] for c in cells if c[0]==j)
        if not covers([(c[3],c[4]) for c in cells if c[0]==j],top): return 'gap j=%d'%j
        M[j]=top; assert j>=1
    assert math.ceil(ch)-math.floor(cl)<=1
    for j in range(1,200):
        for c in (cl,ch):
            p=j-c; v=M.get(j,Fr(0))+max(p,0)-a-b*p
            if v<0: return 'own fails j=%d c=%s v=%s'%(j,c,float(v))
    # j>=200: (1-b)(j-c)>=a increasing in j
    assert (1-b)*(200-ch)>=a
    return 'side-OK M=%s'%{j:float(M[j]) for j in sorted(M)}
if __name__=='__main__':
    fs=sys.argv[1:] or sorted(glob.glob('certificates/*.txt'),key=lambda f:Fr(f.split('_')[1]))
    U=[];bad=0
    for f in fs:
        r=check(f); bad+=not r.startswith('side-OK'); print(f.split('/')[-1][:-4],r)
        hyb,cl,ch,*_=parse(f)
        if U and cl<=U[-1][1]: U[-1][1]=max(U[-1][1],ch)
        else: U.append([cl,ch])
    print('bad',bad,'n',len(fs),'union',[(str(float(x)),str(float(y))) for x,y in U])
