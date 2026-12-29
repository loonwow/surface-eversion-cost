import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from two import *
def qform(h,g,lam,ns):
    uu,vv=ends_uv(h); L=0
    for l,m,u,v in zip(lam,ns,uu,vv): L=L+l*np.einsum('k,i,j->kij',m,b1(g.M,np.array([u]))[0][0],b1(g.M,np.array([v]))[0][0])
    return L
def side(h,g,f,c0,d,L,sg,mu,q0=.03,stopW=7.3):
    size=np.sqrt((g.at(c0)**2).mean()*3); qc=np.vdot(L,c0); s=q0*size*sg; d=d*s/np.vdot(L,d); fr=[c0+t*d for t in(.25,.5,.75,1.)]; K=4000/size**2
    def obj(x):
        w,G_=g.W(x,True,mu); e=np.vdot(L,x)-qc-s; return w+K*e*e,G_+2*K*e*L
    c,st=descend(g,f,fr[-1],obj,g.pre,400,fr,maxstep=.03,every=2,stop=lambda w:w<15.6*np.pi,tol=1e-7); W1=f.W(c)/np.pi; n1=len(fr); q1=(np.vdot(L,c)-qc)/size
    if W1>15.99: return c,fr,W1,q1,n1,'nohold'
    c,st=descend(g,f,c,lambda x:g.W(x,True,mu),g.pre,1500,fr,maxstep=.04,stop=lambda w:w<stopW*np.pi); fr.append(c); return c,fr,W1,q1,n1,st
if __name__=="__main__":
    sd=int(sys.argv[1]); T=float(sys.argv[2]); M=16; rng=np.random.default_rng(277+sd); t0=time.time(); n=5*M+4; g=G(M,n); f=G(M,2*n,.013); res=[]
    while time.time()-t0<T:
        j=int(rng.integers(2,5)); tau=[1j*rng.uniform(1,2),.5+1j*rng.uniform(.5,1.5),rng.uniform(0,.5)+1j*rng.uniform(.9,1.4)][rng.integers(3)]; a=find(rng,j,tau,2)
        if a is None: continue
        h=Halfway(a,j,tau); lr,p=best_center(h); c0=start(h,p,g); W0=g.W(c0)/np.pi
        if abs(W0-16)>.05: continue
        d,lam,ns=pushdir(h,g,c0); L=qform(h,g,lam,ns); ends=[]
        for sg in(1,-1):
            c,fr,W1,q1,n1,st=side(h,g,f,c0,d,L,sg,.05); We=f.W(c)/np.pi; Ws=np.array([f.W(x) for x in fr])/np.pi
            ends.append((We,Ws.max(),Ws[n1-1:].max(),classify(g,c) if We<8 else f"vol {f.info(c)['vol']:+.2f}",c,W1,q1,st))
        res.append((W0,tau,j,a,p,ends)); print(f"W0 {W0:.4f} lam {np.round(lam,2)} tau {tau:.2f} j{j} | "+" | ".join(f"{x[0]:.2f} pk{x[1]:.3f} rel{x[5]:.2f},{x[2]:.2f} q{x[6]:+.3f} {x[7]} {x[3]}" for x in ends),flush=True)
        pickle.dump(res,open(f'hold{sd}.pkl','wb'))
