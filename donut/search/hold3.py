import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from hold2 import *
sd=int(sys.argv[1]); T=float(sys.argv[2]); M=20; rng=np.random.default_rng(int(sys.argv[3])+sd); t0=time.time(); n=5*M+4; g=G(M,n); f=G(M,2*n,.013); res=[]; g1=G(12,64)
while time.time()-t0<T:
    j=int(rng.integers(2,5)); tau=[1j*rng.uniform(1,2.6),.5+1j*rng.uniform(.5,2.4),rng.uniform(0,.5)+1j*rng.uniform(.9,2.4)][rng.integers(3)]; a=find(rng,j,tau,2)
    if a is None: continue
    h=Halfway(a,j,tau); lr,p=best_center(h); W0=g1.W(start(h,p,g1))/np.pi
    if abs(W0-16)>.12: continue
    c0=start(h,p,g); W0=g.W(c0)/np.pi
    if abs(W0-16)>.01: continue
    d,lam,ns=fulldir(h,g,c0); ends=[]
    for sg in(1,-1):
        for q0 in(.03,.015,.008):
            r=side(h,g,f,c0,d,lam,ns,sg,.03,q0=q0)
            if r[6]!='nohold': break
        c,fr,W1,q1,tg,n1,st=r; We=f.W(c)/np.pi; Ws=np.array([f.W(x) for x in fr])/np.pi
        ends.append((We,Ws.max(),Ws[n1-1:].max(),classify(g,c) if We<8 else f"vol {f.info(c)['vol']:+.2f}",c,W1,q1,tg,st,q0,n1,np.array(fr) if We<8.6 else None))
        if st=='nohold': break
    res.append((W0,tau,j,a,p,ends)); print(f"W0 {W0:.4f} lam {np.round(lam,2)} tau {tau:.2f} j{j} | "+" | ".join(f"{x[0]:.2f} pk{x[1]:.3f} rel{x[5]:.2f},{x[2]:.2f} q{x[6]:+.3f} {x[8]} {x[3]}" for x in ends),flush=True)
    pickle.dump(res,open(f'holdc{sys.argv[3]}_{sd}.pkl','wb'))
