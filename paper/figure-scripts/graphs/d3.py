import numpy as np
from fast import *
NEW=np.array([7,5,1/3,4,2/3,3,5,3/16,1]); pi=np.pi
# bending per unit area of the sphere, equal-area chart (longitude, Z); average density times 4 pi = W
n,m=40,80; Z=(np.arange(n)+.5)/n*2-1; ph=(np.arange(m)+.5)/m*2*pi
z,P=np.meshgrid(Z,ph,indexing='ij'); R=np.sqrt(1-z*z); p=np.stack([R*np.cos(P),R*np.sin(P),z]).reshape(3,-1)
e1=np.stack([-np.sin(P),np.cos(P),0*P]).reshape(3,-1); e2=np.cross(p,e1,axis=0)
f=Fam(pts=(p,e1,e2,np.full(n*m,4*pi/(n*m))))
out=[]
for s in (0,.5,1,2,5):
    F=f.jets(f.coef(NEW,np.array([s])),NEW[7]); M,g,tr=f.dens(F); d=(M*M/(4*g**2.5))[0]
    print(s,'W/pi',(d*f.w).sum()/pi,'density max',d.max(),'min',d.min(),'median',np.median(d), 'share in top 10%',np.sort(d)[-n*m//10:].sum()/d.sum()); out.append(d.reshape(n,m))
np.save('dens.npy',np.array(out))
