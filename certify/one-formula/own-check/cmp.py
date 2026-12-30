import sys; sys.argv=['x','1']
from one2 import *
import numpy as np
b=0;m=9
D=1<<26
for l in open('/tmp/x/one/out/main.txt'):
    w=l.split();i=w.index('NODES')
    for k in (3,12):
        s=int(w[i+2+3*k])/D;lo=int(w[i+3+3*k])/2**60;hi=int(w[i+4+3*k])/2**60
        e=curve(1.5,6,5,[s])[0][0]*1.0
        e*=np.pi
        ok=lo-2e-6<=e<=hi+2e-6; b+=ok; 
        if not ok: print(s,lo,e,hi)
print(b,'of',64)
