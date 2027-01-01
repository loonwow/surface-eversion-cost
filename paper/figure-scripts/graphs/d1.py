import numpy as np
from fast import *
NEW=np.array([7,5,1/3,4,2/3,3,5,3/16,1]); pi=np.pi
f=Fam(64,64); g=Fam(48,48)
def area(f,P,s):
    F=f.jets(f.coef(P,np.atleast_1d(s)),P[7]); M,gg,tr=f.dens(F); k=(1+np.atleast_1d(s)**2)**-1.5
    return (np.sqrt(gg)*f.w).sum(-1)/k**2
t=np.linspace(0,1,201)[:-1]; s=t/(1-t)
W,c=f.W(NEW,s,True); W2=g.W(NEW,s); print('err',abs(W-W2).max()); A=area(f,NEW,s)
print('max after 0',W[1:].max(),'monotone',(np.diff(W)<0).all(), 'min crease',c.min(),s[c.argmin()])
for x in (0,.01,.05,.1,.25,.5,1,2,5): 
    w,cc=f.W(NEW,np.array([x]),True); print(x,w[0],16-w[0],cc[0],area(f,NEW,np.array([x]))[0]/pi)
np.savetxt('curve.txt',np.c_[t,s,W,c,A])
for j,n in enumerate('a b c d e f g h'.split()):
    r=[]
    for m in (.8,.9,.95,1.05,1.1,1.2):
        P=NEW.copy(); P[j]*=m; w=g.W(P,np.r_[.02,.05,np.linspace(.1,3,40)]); r.append(round(w.max(),2))
    print(n,r)
