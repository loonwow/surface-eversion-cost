import numpy as np
from fast import *
from cls import link, meridian
def curve(g,c,u,v):
    B=b1(g.M,u); D=b1(g.M,v); e=lambda i,j: np.einsum('ti,xij,tj->tx',B[i],c,D[j]); return e(0,0),e(1,0),e(0,1)
def lmat(g,c,eps=None,N=1600):
    t=2*np.pi*np.arange(N)/N; o=0*t; size=np.sqrt((g.at(c)**2).mean()*3); out=np.zeros((2,2)); cur=[(t,o+.3),(o+1.1,t)]
    for i in(0,1):
        for j in(0,1):
            P=curve(g,c,*cur[i])[0]; f,fu,fv=curve(g,c,*cur[j]); n=np.cross(fu,fv); n/=np.linalg.norm(n,axis=1)[:,None]; out[i,j]=link(P,f+(eps or .04)*size*n)
    return out
def classify(g,c):
    L=lmat(g,c); Li=np.round(L).astype(int); l,r=meridian(Li); vol=g.info(c)['vol']; m,lo=(l,r) if vol>0 else (r,l)
    return f"vol {vol:+.3f} meridian {m} longitude {lo} (err {abs(L-Li).max():.2f})"
if __name__=="__main__":
    g=G(8,48); R=2**.5; T=lambda U,V:np.stack([(R+np.cos(V))*np.cos(U),(R+np.cos(V))*np.sin(U),np.sin(V)])
    for F in (T(g.U,g.V),T(g.V,g.U),T(-g.U,g.V),T(g.U+g.V,g.V),T(g.U,g.V+2*g.U)): c=g.fit(F); print(lmat(g,c).round(2).tolist(),classify(g,c))
