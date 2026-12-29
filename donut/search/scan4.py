import sys,time,numpy as np
sys.dont_write_bytecode=True
sys.path[:0]=['/tmp/w','donut','.']
from ends4 import *; from torus import TGrid; from flow import energy
sd=int(sys.argv[1]); rng=np.random.default_rng(sd); t0=time.time(); M=10; g=TGrid(M,52,52); U,V=g.u/2/np.pi+.0037,g.v/2/np.pi+.0051
def phi2(h,u,v):
    z=u+v*h.tau; F=np.repeat(h.C[:,None],z.size,1)
    for i in range(4):
        w,_=red(z-h.a[i],h.tau); t=[th(1,w,h.tau,d) for d in(0,1,2)]; F=F-h.c[:,i][:,None]*(t[2]/t[0]-(t[1]/t[0])**2)
    return (abs(F)**2).sum(0)
def best_center(h):
    X=h.X(U,V); p2=phi2(h,U,V); m=np.median(X,0); r=np.median(np.linalg.norm(X-m,axis=1)); 
    f=lambda p:(lambda q:np.log(q.max()/q.min()))(p2/((X-p)**2).sum(1)**2)
    P=[(f(p),p) for p in m+rng.normal(size=(150,3))*r*rng.uniform(.3,2,(150,1))]; b=min(P,key=lambda t:t[0]); s=r*.3
    for _ in range(150):
        q=b[1]+rng.normal(size=3)*s; v=f(q)
        if v<b[0]: b=(v,q)
        else: s*=.97
    return b
if __name__=="__main__":
    res=[]
    while time.time()-t0<float(sys.argv[2]):
        tau=[1j,1.3j,1.7j,.5+.9j,.5+.5j*3**.5,.25+1.0j][rng.integers(6)]; j=int(rng.integers(2,5)); a=find(rng,j,tau,3)
        if a is None: continue
        h=Halfway(a,j,tau); lr,p=best_center(h); X=h.X(U,V)-p; Y=X/(X*X).sum(1)[:,None]; Y/=np.sqrt((Y*Y).mean()); W=energy(g,g.fit(Y),False)/np.pi
        res.append((W,lr,tau,j,a,p)); 
    res.sort(key=lambda r:abs(r[0]-16)); import pickle; pickle.dump(res[:40],open(f'scan{sd}.pkl','wb'))
    print(sd,len(res),*[f"\n  W {r[0]:.3f} logratio {r[1]:.1f} tau {r[2]:.2f} j {r[3]} a {np.round(r[4][1:],3)}" for r in res[:7]])
