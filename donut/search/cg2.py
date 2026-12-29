import sys,time,numpy as np
sys.dont_write_bytecode=True
import cg; from cg import X,B; from fast import *; from cls2 import classify
AL=.7
def zmap(g): t=lambda x:(lambda s:s-AL*np.sin(2*np.pi*s)/(2*np.pi))(x/2/np.pi-.5); return t(g.U)+1j*t(g.V)
def surf(g,p,delta,theta,r1=.05,r2=.2):
    z=zmap(g); z=np.where(abs(z)<1e-7,1e-7,z); Y=X(z)-p[:,None,None]; f=Y/(Y*Y).sum(0); c=2*B*B/3
    s=np.conj(z); r=abs(z); q=np.clip((r2-r)/(r2-r1),0,1); chi=q**3*(10-15*q+6*q*q)
    w=-3*delta**2*np.exp(-4j*theta)*np.conj(s)/c*chi; h=3*delta/c*(np.exp(2j*theta)*s*s).real*chi
    return f+np.stack([w.real,w.imag,h])
if __name__=="__main__":
    rng=np.random.default_rng(0); M=36; g=G(M,184); f=G(M,368,.01); P=X(zmap(G(8,120,.02))); best=[]
    for sc in(1,2,4,8):
        L=[]
        for _ in range(300):
            p=rng.normal(size=3)*sc; d=np.sqrt(((P-p[:,None,None])**2).sum(0)).min(); L.append((d/(1+np.linalg.norm(p)),p))
        best.append(max(L,key=lambda t:t[0]))
    for d,p in best:
        for de,r1,r2 in((.03,.04,.15),(.05,.06,.2),(.08,.1,.25),(.08,.1,.35)):
          for hs in (1,):
            F=surf(g,p,de,0.,r1,r2); c=g.fit(F); print(np.round(p,2),'rel %.2f'%d,'delta',de,r2,'fit err %.1e'%(abs(g.at(c)-F).max()/abs(F).max()),'W/pi %.3f fine %.3f'%(g.W(c)/np.pi,f.W(c)/np.pi),'minJ %.4f vol %.2f'%(f.info(c)['minJ'],f.info(c)['vol']),flush=True)
