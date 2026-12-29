# is the four-sheet crossing at Psi transverse in space-time along the falling path?
from fractions import Fraction as F
import numpy as np
s3=3**.5; co=[list(map(int,l.split())) for l in open('/mnt/project-files/eversion-paper/certify/exact/coeffs.txt') if l.strip()]
def C1(z):
    p=np.array([2*z.real,2*z.imag,1-abs(z)**2])/(1+abs(z)**2)
    return sum(np.array(c)/65536*p[0]**i*p[1]**j*p[2]**l for k,i,j,l,*c in co if k==1)
r1=complex((2-s3)**.5); r2=1j*(2+s3)**.5
out=[]
for z in (r1,-r1,r2,-r2):
    D=z**4+2*s3*z*z-1; Dp=4*z**3+4*s3*z
    a=np.array([1j*(z**3-z),z**3+z,.5j*(z**4+1)])/Dp
    n=np.cross(a.real,a.imag); n/=np.linalg.norm(n); n*=np.sign(n[2]); v=C1(z)@n
    out.append((n,v)); print('D',abs(D),'a.a',abs(a@a),'n',n,'v',v)
M=np.array([[*n,-v] for n,v in out]); print('det 4x4',np.linalg.det(M),'n1+n2-n3-n4',M[0,:3]+M[1,:3]-M[2,:3]-M[3,:3],'v1+v2-v3-v4',out[0][1]+out[1][1]-out[2][1]-out[3][1])
print('3x3 minors',[np.linalg.det(np.delete(M[:,:3],i,0)) for i in range(4)])
