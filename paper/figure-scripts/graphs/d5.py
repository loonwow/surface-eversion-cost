import numpy as np
from fast import *
NEW=np.array([7,5,1/3,4,2/3,3,5,3/16,1])
# smallest stretching factor of G_theta = (cos th)^3 F_s, s=tan th, over the sphere
f=Fam(96,96)
def sig(s):
    F=f.jets(f.coef(NEW,np.atleast_1d(s)),NEW[7]); a,b=F[...,:,0,:],F[...,:,1,:]; E,G,M=(a*a).sum(-2),(b*b).sum(-2),(a*b).sum(-2)
    return np.sqrt((E+G)/2-np.sqrt(((E-G)/2)**2+M*M)).min(-1)
t=np.linspace(0,1,201)[:-1]; s=t/(1-t); v=np.concatenate([sig(x) for x in s]); print(v.min(),s[v.argmin()],v[0],v[-1]); np.savetxt('sig.txt',np.c_[t,s,v])
x=np.linspace(.5,8,301); y=np.concatenate([sig(a) for a in x]); print(y.min(),x[y.argmin()])
