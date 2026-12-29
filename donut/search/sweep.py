import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from scan4 import *; from fast import *; from cls2 import classify
sd=int(sys.argv[1]); T=float(sys.argv[2]); rng=np.random.default_rng(1000+sd); t0=time.time(); M=12; n=5*M+4; g=G(M,n); f=G(M,2*n,.013); obj=lambda x:g.W(x,True,.2); res=[]
while time.time()-t0<T:
    tau=[1j,1.3j,1.7j,.5+.9j,.5+.5j*3**.5,.25+1.0j,2.2j,.5+1.3j,.5+.6j][rng.integers(9)]; j=int(rng.integers(2,5)); a=find(rng,j,tau,3)
    if a is None: continue
    h=Halfway(a,j,tau); lr,p=best_center(h)
    X=(h.X((g.U/2/np.pi+.0037).ravel(),(g.V/2/np.pi+.0051).ravel())-p).T; c0=g.fit((X/(X*X).sum(0)).reshape(3,n,n)); c0/=np.linalg.norm(c0)/6; W0=g.W(c0)/np.pi
    if abs(W0-16)>.7: continue
    ends=[]; dirs=[]; e,vs=lowest(g,c0,g.pre,1,40); d=vs[0]; d=d*.05*np.sqrt((g.at(c0)**2).mean()*3)/np.sqrt((g.at(d)**2).sum(0)).max()
    for sg in(1,-1):
        fr=[c0+sg*d]; c,st=descend(g,f,fr[0],obj,g.pre,900,fr,stop=lambda w:w<7.3*np.pi); We=f.W(c)/np.pi; pk=max(f.W(x) for x in fr)/np.pi
        ends.append((We,pk,classify(g,c) if We<8 else f"vol {f.info(c)['vol']:+.2f}"))
    res.append((W0,tau,j,a,p,ends)); print(f"W0 {W0:.3f} tau {tau:.2f} j{j} | "+" | ".join(f"{x[0]:.2f} pk{x[1]:.2f} {x[2]}" for x in ends),flush=True)
pickle.dump(res,open(f'sw{sd}.pkl','wb'))
