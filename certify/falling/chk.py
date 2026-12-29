# ordinary floating point slope on the cubic, compared with the guaranteed ranges
import sys; sys.argv=['x']; sys.path.insert(0,'/tmp/w/mono')
from core import *
import re,glob
C=np.load('/tmp/w/cubic/cubic.npz')['C']; H=[np.linalg.lstsq(HM,c,rcond=None)[0] for c in C]
P=Prob(5,100,200); bad=0;n=0
for f in sorted(glob.glob('out/m*.txt')):
    for l in open(f):
        m=re.match(r'leg 0 t \[([\d.]+),([\d.]+)\] immersed, dW/dt in \[(.*?),(.*?)\] pi, W <= ([\d.]+)',l)
        if not m: continue
        a,b,lo,hi,U=map(float,m.groups())
        for s in (a,(a+b)/2,b):
            z=P.parts(s*H[0]+s*s*H[1]+s**3*H[2],0.); d=(z[2]*(H[0]+2*s*H[1]+3*s*s*H[2])).sum()/np.pi; n+=1
            if not(lo-1e-4<=d<=hi+1e-4 and z[0]/np.pi<=U+1e-6): bad+=1; print('OUT',s,d,lo,hi,z[0]/np.pi,U)
print(n,'points,',bad,'outside')
