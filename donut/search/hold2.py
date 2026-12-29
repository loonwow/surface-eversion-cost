"""As hold.py but the four sheet points themselves are held near the halfway point (each moved lambda_i*s along its normal)
until the energy is below 16pi; after that a four-sheet point is impossible, so the two sides are truly different sides."""
import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from two import *
def side(h,g,f,c0,d,lam,ns,sg,mu,q0=.03,stopW=7.3,iters=2500):
    size=np.sqrt((g.at(c0)**2).mean()*3); uu,vv=ends_uv(h); B=[np.outer(b1(g.M,np.array([u]))[0][0],b1(g.M,np.array([v]))[0][0]) for u,v in zip(uu,vv)]; s=q0*size*sg
    P0=[np.array([np.vdot(b,c0[i]) for i in range(3)]) for b in B]; T=[p+l*s*m for p,l,m in zip(P0,lam,ns)]; K=300/size**2
    d=d*s; fr=[c0+t*d for t in(.25,.5,.75,1.)]
    def obj(x):
        w,G_=g.W(x,True,mu)
        for b,t in zip(B,T):
            e=np.array([np.vdot(b,x[i]) for i in range(3)])-t; w+=K*e@e; G_=G_+2*K*e[:,None,None]*b
        return w,G_
    c,st=descend(g,f,fr[-1],obj,g.pre,500,fr,maxstep=.02,every=2,stop=lambda w:w<15.9*np.pi,tol=1e-7); W1=f.W(c)/np.pi; n1=len(fr)
    off=[(m@(np.array([np.vdot(b,c[i]) for i in range(3)])-p))/size for b,p,m in zip(B,P0,ns)]; tang=max(np.linalg.norm(np.array([np.vdot(b,c[i]) for i in range(3)])-t) for b,t in zip(B,T))/size
    if W1>15.99: return c,fr,W1,np.dot(lam,off),tang,n1,'nohold'
    c,st=descend(g,f,c,lambda x:g.W(x,True,mu),g.pre,iters,fr,maxstep=.04,stop=lambda w:w<stopW*np.pi); fr.append(c); return c,fr,W1,np.dot(lam,off),tang,n1,st
def fulldir(h,g,c0):
    d,lam,ns=pushdir(h,g,c0); d=d/np.abs(1.); return d,lam,ns
if __name__=="__main__":
    sd=int(sys.argv[1]); T=float(sys.argv[2]); M=16; rng=np.random.default_rng(277+sd); t0=time.time(); n=5*M+4; g=G(M,n); f=G(M,2*n,.013); res=[]
    while time.time()-t0<T:
        j=int(rng.integers(2,5)); tau=[1j*rng.uniform(1,2),.5+1j*rng.uniform(.5,1.5),rng.uniform(0,.5)+1j*rng.uniform(.9,1.4)][rng.integers(3)]; a=find(rng,j,tau,2)
        if a is None: continue
        h=Halfway(a,j,tau); lr,p=best_center(h); c0=start(h,p,g); W0=g.W(c0)/np.pi
        if abs(W0-16)>.05: continue
        d,lam,ns=fulldir(h,g,c0); ends=[]
        for sg in(1,-1):
            c,fr,W1,q1,tg,n1,st=side(h,g,f,c0,d,lam,ns,sg,.03); We=f.W(c)/np.pi; Ws=np.array([f.W(x) for x in fr])/np.pi
            ends.append((We,Ws.max(),Ws[n1-1:].max(),classify(g,c) if We<8 else f"vol {f.info(c)['vol']:+.2f}",c,W1,q1,tg,st))
        res.append((W0,tau,j,a,p,ends)); print(f"W0 {W0:.4f} lam {np.round(lam,2)} tau {tau:.2f} j{j} | "+" | ".join(f"{x[0]:.2f} pk{x[1]:.3f} rel{x[5]:.2f},{x[2]:.2f} q{x[6]:+.3f} t{x[7]:.3f} {x[8]} {x[3]}" for x in ends),flush=True)
        pickle.dump(res,open(f'holdb{sd}.pkl','wb'))
