# EXACT checker for the edge inequality (EI) at kappa=1/10 (Fractions/integers only; shares no code with gen10.py).
# usage: python3 chk10.py mult10.json cert10.json
import json,sys
from fractions import Fraction as Fr
from itertools import product
M=json.load(open(sys.argv[1]));Ct=json.load(open(sys.argv[2]))
a,b,kap=Fr(4,5),Fr(7,10),Fr(1,10);cut=[Fr(-1),Fr(-4,5),Fr(0),Fr(3,5),Fr(6,5),Fr(7,3)]
cells=[[Fr(z) for z in c] for c in M['cells']];sh=Fr(M['sh'])
assert len(cells)==10 and sh>=0
def mtop(c):   # largest m compatible with G<=b on the cell
    lo,hi=cut[c%5],cut[c%5+1]
    return b-(1-b)*lo if lo>=0 else b-b*(-hi)
# multiplier conditions: omega>0, k<=omega, l>=0 on {G<=b} (l affine, check vertices of the trapezoid)
for c,(k,l0,l1,l2,om) in enumerate(cells):
    assert om>0 and 0<=k<=om
    for p in(cut[c%5],cut[c%5+1]):
        for m in(Fr(0),b-((1-b)*p if p>0 else -b*p)):
            assert m>=0 and l0+l1*p+l2*m>=0
    if c%5==0: assert (k,l0,l1,l2,om)==(1,0,0,0,1)
class V:  # a vertex state
    def __init__(s,c,p,m,x):
        s.k,l0,l1,l2,s.w=cells[c];s.l=l0+l1*p+l2*m;pos=cut[c%5]>=0
        s.mu=m+p if pos else m;s.nu=m if pos else m-p;s.D=s.mu if pos else s.nu;s.m=m;s.p=p;s.x=x;s.h=b-(1-b)*s.mu-b*s.nu
def half(u,v,t): # D_u * e(u;v)
    return u.D*(u.w*((a-u.h)*u.x-v.h)-u.k*u.m*u.x-u.l*(v.nu+v.p*u.x))+u.k*t*(1-t)+u.l*t*t
def value(ci,cj,xi,xj,pt,y):
    p,m,q,w,t=pt;u=V(ci,p,m,xi);v=V(cj,q,w,xj);n2=(xi==Fr(1,2))+(xj==Fr(1,2))
    E=half(u,v,t)*v.D+half(v,u,t)*u.D+(2*sh if n2==2 else -sh if n2==1 else 0)*u.D*v.D
    return E-y[0]*(u.mu*v.mu-t*t)-y[1]*(u.nu*v.nu-(1-t)**2)-u.D*v.D*(y[2]*u.h+y[3]*v.h)
def bern_ok(vals):   # vals: dict index in {0,1,2}^5 -> value ; all Bernstein coefficients >=0 ?
    for ax in range(5):
        new={}
        for ix,v in vals.items():
            if ix[ax]==1:
                a0=vals[ix[:ax]+(0,)+ix[ax+1:]];a2=vals[ix[:ax]+(2,)+ix[ax+1:]];new[ix]=2*v-(a0+a2)/2
            else:new[ix]=v
        vals=new
    return min(vals.values())
nl=[0,0]
def walk(tr,info,box):
    if tr[0]=='s':
        v=tr[1];l,h=box[v];mid=(l+h)/2
        walk(tr[2],info,box[:v]+[(l,mid)]+box[v+1:]);walk(tr[3],info,box[:v]+[(mid,h)]+box[v+1:]);return
    ci,cj,xi,xj=info
    if tr[0]=='v':  # h<=0 (G>=b, so not in the domain h>0) at one end on the whole box (h affine in (p,m), decreasing in m)
        ok=False
        for c,o in((ci,0),(cj,2)):
            ok|=all(V(c,p,box[o+1][0],Fr(0)).h<=0 for p in box[o])
        assert ok;nl[1]+=1;return
    y=[Fr(z).limit_denominator(10**6) if z>0 else Fr(0) for z in tr[1:]];assert all(z>=0 for z in y)
    g=[(l,(l+h)/2,h) for l,h in box];vals={ix:value(ci,cj,xi,xj,[g[r][ix[r]] for r in range(5)],y) for ix in product(range(3),repeat=5)}
    assert bern_ok(vals)>=0,(info,box);nl[0]+=1
types=[(c,x) for c in range(5) for x in(Fr(0),Fr(1,3))]+[(c,Fr(1,2)) for c in range(5,10)]
have={(o['i'],Fr(o['xi']),o['j'],Fr(o['xj'])):o['tree'] for o in Ct}
npair=0
for z,(ci,xi) in enumerate(types):
    for cj,xj in types[z:]:
        if ci%5==0 and cj%5==0:continue   # Lemma H
        # degree 2 in every variable holds by inspection (section on the certificate); t in [0,2]
        walk(have[(ci,xi,cj,xj)],(ci,cj,xi,xj),[(cut[ci%5],cut[ci%5+1]),(Fr(0),mtop(ci)),(cut[cj%5],cut[cj%5+1]),(Fr(0),mtop(cj)),(Fr(0),Fr(2))]);npair+=1
print('ALL OK: pairs',npair,'Bernstein leaves',nl[0],'void leaves',nl[1])
