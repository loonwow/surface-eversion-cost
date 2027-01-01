import numpy as np
from fast import *
from multiprocessing import Pool
NEW=np.array([7,5,1/3,4,2/3,3,5,3/16,1]); NX,NU=121,61
X=np.linspace(0,1,NX//2+1); S=np.where(X>.999,1000,1.8*np.tan(X*np.pi/2)); U=np.linspace(-.9,.9,NU)
def go(i):
    r=[]
    for n in (56,80):
        f=Fam(n,n); p=f.p; 
        pp,e1,e2,_=nodes(n,n); x,y=[J(np.stack([pp[k],e1[k],e2[k],-pp[k],0*pp[k],-pp[k]])) for k in (0,1)]; o=0*x
        V=np.stack([t.c[1:] for t in (o,o,x*x+y*y)])
        F0=f.jets(f.coef(NEW,np.array(S[i])),NEW[7]); r.append([ (lambda q:(q[0]**2/(4*q[1]**2.5)*f.w).sum()/np.pi)(f.dens(F0+u*V)) for u in U])
    return r
if __name__=='__main__':
    with Pool(3) as p: R=np.array(p.map(go,range(len(X))))
    np.savez('land.npz',X=X,S=S,U=U,W=R[:,1],E=abs(R[:,0]-R[:,1])); W=R[:,1]
    print(np.round(W[:, ::5],2)); low=W<24; print('err below 24',abs(R[:,0]-R[:,1])[low].max())
