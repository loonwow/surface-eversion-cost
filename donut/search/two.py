"""two-sided slides, pushing each of the four sheets by eps*lambda_i along its normal, sum lambda_i n_i = 0 (opens the four-sheet point)"""
import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from scan4 import best_center,find,Halfway; from fast import *; from cls2 import classify,curve
OFF=(.0037,.0051)
def start(h,p,g):
    n=g.n; X=(h.X((g.U/2/np.pi+OFF[0]).ravel(),(g.V/2/np.pi+OFF[1]).ravel())-p).T; c0=g.fit((X/(X*X).sum(0)).reshape(3,n,n)); return c0/(np.linalg.norm(c0)/6)
def ends_uv(h):
    v=h.a.imag/h.tau.imag; u=(h.a-v*h.tau).real; return 2*np.pi*(u-OFF[0]),2*np.pi*(v-OFF[1])
def pushdir(h,g,c,width=.7):
    uu,vv=ends_uv(h); Nf=g.normal(c); F=0; ns=[]
    for u,v in zip(uu,vv):
        _,a,b=curve(g,c,np.array([u]),np.array([v])); m=np.cross(a[0],b[0]); ns.append(m/np.linalg.norm(m))
    lam=np.linalg.svd(np.array(ns).T)[2][3]; lam/=abs(lam).max(); w=2*np.pi*h.tau.imag
    for l,u,v in zip(lam,uu,vv):
        q=0
        z=(g.U-u)/(2*np.pi)+(g.V-v)/(2*np.pi)*h.tau; y=np.round(z.imag/h.tau.imag); z=z-y*h.tau; r=np.min([abs(z-np.round(z.real)+k+m*h.tau) for k in(-1,0,1) for m in(-1,0,1)],0)
        dm=min([abs((a-b)+k+m*h.tau) for a in h.a for b in h.a for k in(-1,0,1) for m in(-1,0,1) if abs((a-b)+k+m*h.tau)>1e-9]); F=F+l*np.exp(-(r/(.4*dm))**2)
    return g.fit(F*Nf),lam,np.array(ns)
def slide(g,f,c0,d,eps,mu,stopW=7.3,iters=1200):
    size=np.sqrt((g.at(c0)**2).mean()*3); d=d*eps*size/np.sqrt((g.at(d)**2).sum(0)).max(); fr=[c0+d]; obj=lambda x:g.W(x,True,mu)
    c,st=descend(g,f,fr[0],obj,g.pre,iters,fr,maxstep=.04,stop=lambda w:w<stopW*np.pi); fr.append(c); return c,st,fr
if __name__=="__main__":
    sd=int(sys.argv[1]); T=float(sys.argv[2]); M=16; rng=np.random.default_rng(177+sd); t0=time.time(); n=5*M+4; g=G(M,n); f=G(M,2*n,.013); res=[]
    while time.time()-t0<T:
        j=int(rng.integers(2,5)); tau=[1j*rng.uniform(1,2),.5+1j*rng.uniform(.5,1.5),rng.uniform(0,.5)+1j*rng.uniform(.9,1.4)][rng.integers(3)]; a=find(rng,j,tau,2)
        if a is None: continue
        h=Halfway(a,j,tau); lr,p=best_center(h); c0=start(h,p,g); W0=g.W(c0)/np.pi
        if abs(W0-16)>.05: continue
        d,lam,ns=pushdir(h,g,c0); ends=[]
        for sg in(1,-1):
            c,st,fr=slide(g,f,c0,d,.03*sg,.1); We=f.W(c)/np.pi; pk=max(f.W(x) for x in fr)/np.pi; ends.append((We,pk,classify(g,c) if We<8 else f"vol {f.info(c)['vol']:+.2f}",c))
        res.append((W0,tau,j,a,p,ends)); print(f"W0 {W0:.4f} lam {np.round(lam,2)} tau {tau:.2f} j{j} | "+" | ".join(f"{x[0]:.2f} pk{x[1]:.3f} {x[2]}" for x in ends),flush=True)
        pickle.dump(res,open(f'two{sd}.pkl','wb'))
