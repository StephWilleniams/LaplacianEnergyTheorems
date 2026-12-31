import glob
from chky import *
for f in sorted(glob.glob('certY/*.txt')):
    s=Cert(f[:-4])
    try: s.side()
    except Bad as e: print(f,e,[x[:6] for x in s.cells if not(1<=x[2]<=x[3]<=x[1] and 0<=x[4]<x[5])])
