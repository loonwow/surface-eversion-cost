# independent double-precision check of the final formula (numpy only)
import numpy as np
s3=3**.5; t0=max(r.real for r in np.roots([3,-6,3,-4]) if abs(r.imag)<1e-12); s0=t0**.5
x,w=np.polynomial.legendre.leggauss(200); ph=(x+1)*np.pi/4; w=w*np.pi/4; s=s0*np.sin(ph); g=w*s0*np.cos(ph)/np.sqrt(4-3*s*s*(1-s*s)**2)
A,B=g.sum(),(g*s**4).sum()
print("A",A,"B",B,"formula",363/10+1172/45*A+1348/15*B-674*s3*np.pi/135,"expected 92.68593795455773")
