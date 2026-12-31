import sys
from cert import *
ok=bad=0
for l in sys.stdin:
    s=l.split();
    if s[0]!='FAIL':print(l.strip());continue
    A=parse(s[2]);T=Fr(22)*(1-Fr(alpha(A),15));b,o=cert(A,T)
    if o:ok+=1
    else:bad+=1;print('UNCERTIFIED',s[2],b,float(T))
print('second-look graphs settled by exact rational certificate',ok,'not settled',bad)
