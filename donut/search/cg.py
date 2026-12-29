"""Inverted Chen-Gackstatter torus (genus 1 minimal surface, one Enneper end): energy 12 pi, one branch point like zeta^3.
The branch point is replaced by a small Enneper cap of size delta and turn angle theta -> smooth immersed donuts near 12 pi."""
import sys,time,numpy as np
sys.dont_write_bytecode=True
from ends4 import th; from fast import *; from cls2 import classify
tau=1j
def wp(z):   # zeta, wp, wp' for lattice <1,i>
    z=np.asarray(z,complex); m=np.round(z.real)+1j*np.round(z.imag); w=z-m; t=[th(1,w,tau,d) for d in range(4)]
    a=t[1]/t[0]; z1=a+np.pi*w; p=-(t[2]/t[0]-a*a)-np.pi; pp=-(t[3]/t[0]-3*t[2]*t[1]/t[0]**2+2*a**3)
    return z1+np.pi*np.conj(m),p,pp
g2=None
def setup():
    global g2,B
    _,p,pp=wp(np.array([.21+.33j])); g2=((4*p**3-pp**2)/p)[0].real; B=np.sqrt(3*np.pi/(2*g2))
setup()
def X(z):
    ze,p,pp=wp(z); A=-ze; C=B*B*(2/3*pp-2/3*g2*z); return np.stack([((A-C)/2).real,(1j*(A+C)/2).real,(B*p).real])
def surf(g,p,delta,theta,r1=.16,r2=.42,off=(.5,.5)):
    z=(g.U/2/np.pi-off[0])+1j*(g.V/2/np.pi-off[1]); z=np.where(abs(z)<1e-9,1e-9,z); Y=X(z)-p[:,None,None]; f=Y/(Y*Y).sum(0); c=2*B*B/3
    s=np.conj(z); r=abs(z); q=np.clip((r2-r)/(r2-r1),0,1); chi=q**3*(10-15*q+6*q*q)
    w=-3*delta**2*np.exp(-4j*theta)*np.conj(s)/c*chi; h=3*delta/c*(np.exp(2j*theta)*s*s).real*chi
    return f+np.stack([w.real,w.imag,h])
if __name__=="__main__":
    print('g2',g2,'B',B); z=np.array([.13+.21j]); print('periods',np.abs(X(z+1)-X(z)).max(),np.abs(X(z+1j)-X(z)).max())
    rng=np.random.default_rng(0); g=G(24,124); f=G(24,248,.01); Z=(g.U/2/np.pi-.5)+1j*(g.V/2/np.pi-.5)+1e-9; P=X(Z)
    best=[]
    for _ in range(400):
        p=rng.normal(size=3)*3; d=np.sqrt(((P-p[:,None,None])**2).sum(0)).min(); best.append((d,p))
    best.sort(key=lambda t:-t[0]/(1+np.linalg.norm(t[1])))
    for d,p in best[:6]:
        for de in(.2,.12):
            c=g.fit(surf(g,p,de,0.)); print(np.round(p,2),'dist %.2f'%d,'delta',de,'W/pi %.3f fine %.3f'%(g.W(c)/np.pi,f.W(c)/np.pi),{k:round(float(v),3) for k,v in f.info(c).items()})
