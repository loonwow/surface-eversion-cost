import sys;sys.path.insert(0,'/tmp/w');sys.argv=['x','150']
from end import *
k=44950/65536;Q=k*np.array([[8,15,0],[15,-8,0],[0,0,-17.]]);T=tgt(Q)
import itertools
bad=0;cnt=0
for l in open('/tmp/w/leg/out/main.txt'):
    w=l.split();n=w.index('NODES');v=list(map(int,w[n+2:n+2+48]))
    for a in range(0,48,15):
        t=v[a]/2**26;x=val([[(1-t)*P1[i][c]+t*T[i][c] for c in range(3)] for i in (0,1)])[0]*np.pi
        lo,hi=v[a+1]/2**60,v[a+2]/2**60;cnt+=1;bad+=not(lo-1e-9<=x<=hi+1e-9);print(round(t,3),"%.10f %.3e %.3e"%(x,x-lo,hi-x))
print('independent values outside the certified range:',bad,'of',cnt)
