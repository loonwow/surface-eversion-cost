"""ordinary floating point: look first"""
import numpy as np, sys
from surface import *
k=lambda a,b=1: np.sqrt(3.) if a=='r3' else a/b
def disc(nr,nt):
    t,w=np.polynomial.legendre.leggauss(nr); r=(t+1)/2; w=w/2
    th=(np.arange(nt)+.5)*np.pi/nt
    R,T=np.meshgrid(r,th); Wt=(w*r)[None,:]*(2*np.pi/nt)*np.ones_like(R)
    x,y=R*np.cos(T),R*np.sin(T); return x,y,Wt
def D(S,Wt,u,v):
    m,g=mg(combine(S,u,v)); return (Wt*m*m/(4*g**2.5)).sum()/np.pi, g.min()
if __name__=="__main__":
    for n in ((60,200),(120,400)):
        x,y,Wt=disc(*n); S=pieces(x,y,k,np.ones_like(x))
        print(n)
        for s in (0,.02,.05,.08,.1,.12,.15,.2,.3,.5,.57,.7,1,):
            a,b=D(S,Wt,1,s),D(S,Wt,1,-s); print("P(1,%g)"%s, a[0]+b[0], a[0],b[0], min(a[1],b[1]))
        for s in (.8,.5,.3,0): a,b=D(S,Wt,s,1),D(S,Wt,s,-1); print("P(%g,1)"%s,a[0]+b[0],min(a[1],b[1]))
