# rigorous Gaussian functions: mpmath iv only for + - * / exp log sqrt; Phi by positive series with remainder
from mpmath import iv, mp
from fractions import Fraction as Fr
def I(x):
    if isinstance(x,Fr): return iv.mpf(x.numerator)/iv.mpf(x.denominator)
    return iv.mpf(x)
def phi(x): return iv.exp(-x*x/2)/iv.sqrt(2*iv.pi)
def PhiPos(x): # x>=0 interval; Phi=1/2+phi(x)*sum x^(2k+1)/(2k+1)!!
    if x.b==0: return iv.mpf(1)/2
    t=x; s=x; k=0; x2=x*x
    while True:
        k+=1; t=t*x2/(2*k+1); s=s+t
        q=x2/(2*k+3)
        if q.b<0.5 and (t.b < mp.mpf(2)**(-iv.prec-20)*s.a): break
    s=s+iv.mpf([0,1])*2*t   # remainder <= t*q/(1-q) <= t
    return iv.mpf(1)/2+phi(x)*s
def Phi(x):
    if x.a>=0: return PhiPos(x)
    if x.b<=0: return 1-PhiPos(-x)
    raise ValueError
