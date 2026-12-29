"""accurate two-sided slides: need W0 within .03 of 16 at M=18"""
import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from scan4 import *; from fast import *; from cls2 import classify
sd=int(sys.argv[1]); T=float(sys.argv[2]); M=18; rng=np.random.default_rng(77+sd); t0=time.time(); n=5*M+4; g=G(M,n); f=G(M,2*n,.013); obj=lambda x:g.W(x,True,.1); res=[]
while time.time()-t0<T:
    j=int(rng.integers(2,5)); tau=[1j*rng.uniform(1,2),.5+1j*rng.uniform(.5,1.5),rng.uniform(0,.5)+1j*rng.uniform(.9,1.4)][rng.integers(3)]; a=find(rng,j,tau,2)
    if a is None: continue
    h=Halfway(a,j,tau); lr,p=best_center(h)
    X=(h.X((g.U/2/np.pi+.0037).ravel(),(g.V/2/np.pi+.0051).ravel())-p).T; c0=g.fit((X/(X*X).sum(0)).reshape(3,n,n)); c0/=np.linalg.norm(c0)/6; W0=g.W(c0)/np.pi
    if abs(W0-16)>.03: continue
    e,vs=lowest(g,c0,g.pre,2,45); d=vs[0]; d=d*.02*np.sqrt((g.at(c0)**2).mean()*3)/np.sqrt((g.at(d)**2).sum(0)).max(); ends=[]
    for sg in(1,-1):
        fr=[c0+sg*d]; c,st=descend(g,f,fr[0],obj,g.pre,900,fr,stop=lambda w:w<7.3*np.pi); We=f.W(c)/np.pi; pk=max(f.W(x) for x in fr)/np.pi
        ends.append((We,pk,classify(g,c) if We<8 else f"vol {f.info(c)['vol']:+.2f}",c))
    res.append((W0,tau,j,a,p,ends)); print(f"W0 {W0:.4f} e {np.round(e,2)} tau {tau:.2f} j{j} | "+" | ".join(f"{x[0]:.2f} pk{x[1]:.3f} {x[2]}" for x in ends),flush=True)
pickle.dump(res,open(f'acc{sd}.pkl','wb'))
