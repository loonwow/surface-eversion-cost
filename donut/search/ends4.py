"""Halfway donuts with energy exactly 16 pi: inversions of minimal tori with 4 planar ends, via the spinor formula of
Kusner-Schmitt (dg-ga/9610005). z = u + tau v. Sections S(z-a_i) of an even spin bundle; planar ends <=> skew 4x4 matrix singular;
closing up <=> Gram matrix of the two period vectors is (complex number) x (real positive definite)."""
import numpy as np
def th(j,z,tau,d=0,N=6):
    n=np.arange(-N,N+1); a=.5 if j in(1,2) else 0.; b=.5 if j in(1,4) else 0.
    z=np.asarray(z,complex); m=n+a; e=1j*np.pi*tau*m*m+2j*np.pi*m*b
    return (np.exp(e+2j*np.pi*z[...,None]*m)*(2j*np.pi*m)**d).sum(-1)
def red(z,tau): v=np.round(np.imag(z)/np.imag(tau)); z=z-v*tau; return z,v
def S(j,z,tau): return th(1,0.,tau,1)*th(j,z,tau)/(th(j,0.,tau)*th(1,z,tau))
def Z(z,tau): w,v=red(z,tau); return th(1,w,tau,1)/th(1,w,tau)-2j*np.pi*v
def pre(a,j,tau):
    d=a[:,None]-a[None,:]; A=np.zeros((4,4),complex)
    for p in range(4):
        for q in range(p): A[p,q]=S(j,d[p,q],tau); A[q,p]=-A[p,q]
    pf=A[0,1]*A[2,3]-A[0,2]*A[1,3]+A[0,3]*A[1,2]
    return A,pf/np.abs(A).max()**2
VEC=lambda aa,bb,ab: np.array([aa-bb,1j*(aa+bb),2*ab])
def periods(a,j,tau):
    A,pf=pre(a,j,tau); K=np.linalg.svd(A)[2].conj()[2:]           # rows: two kernel vectors
    z0=.1234+.2345*tau+a.mean(); s=[ (K[k]*S(j,z0-a,tau)).sum() for k in(0,1)]
    # -Z'(z) by theta
    t0,t1,t2=th(1,z0-a,tau),th(1,z0-a,tau,1),th(1,z0-a,tau,2); mZ=-(t2/t0-(t1/t0)**2)
    out=[]
    for p,q in((0,0),(1,1),(0,1)):
        c=K[p]*K[q]; out.append((c,s[p]*s[q]-(c*mZ).sum()))
    c=VEC(*[o[0] for o in out]); C=VEC(*[o[1] for o in out])     # vectors in C^3
    p1=C; p2=C*tau+2j*np.pi*c.sum(1)
    return pf,c,C,p1,p2
def resid(x,j,tau):
    a=np.array([0,x[0]+1j*x[1],x[2]+1j*x[3],x[4]+1j*x[5]]); pf,c,C,p1,p2=periods(a,j,tau)
    g11,g12,g22=p1@p1,p1@p2,p2@p2
    n=np.sqrt(abs(g11)**2+abs(g22)**2+abs(g12)**2)
    return np.array([pf.real,pf.imag,(g11*np.conj(g22)).imag/n**2,(g12*np.conj(g22+g11)).imag/n**2]),(g11,g12,g22)
def find(rng,j,tau,tries=60):
    for _ in range(tries):
        uv=rng.uniform(-.5,.5,(3,2)); z=uv[:,0]+uv[:,1]*tau; x=np.stack([z.real,z.imag],1).ravel()
        for it in range(40):
            r,G=resid(x,j,tau)
            if not np.isfinite(r).all(): break
            if np.abs(r).max()<1e-12: break
            J=np.array([(resid(x+1e-6*e,j,tau)[0]-resid(x-1e-6*e,j,tau)[0])/2e-6 for e in np.eye(6)]).T
            s=-np.linalg.pinv(J,rcond=1e-8)@r; x=x+s*min(1,.1/np.abs(s).max())
        if not np.isfinite(r).all() or np.abs(r).max()>1e-10: continue
        g11,g12,g22=G; s=g22/abs(g22); R=np.array([[g11/s,g12/s],[g12/s,g22/s]]).real
        if np.linalg.eigvalsh(R)[0]<.02*np.linalg.eigvalsh(R)[1]: continue
        a=np.array([0,x[0]+1j*x[1],x[2]+1j*x[3],x[4]+1j*x[5]]); d=a[:,None]-a[None]; d=d[~np.eye(4,dtype=bool)]
        dist=min(np.abs(d+m+n*tau).min() for m in(-1,0,1) for n in(-1,0,1) )
        dist=min(np.abs((d-np.round(d.imag/tau.imag)*tau)+m).min() for m in range(-3,4))
        if dist<.12: continue
        return a
    return None
class Halfway:
    def __init__(s,a,j,tau):
        pf,c,C,p1,p2=periods(a,j,tau); s.a,s.j,s.tau=a,j,tau
        sc=np.sqrt(np.conj(p2@p2)/abs(p2@p2)); w1,w2=p1*sc,p2*sc
        e1=w1/np.sqrt(w1@w1); e2=w2-(w2@e1)*e1; e2=e2/np.sqrt(e2@e2); O=np.stack([e1,e2,np.cross(e1,e2)])
        s.c=1j*O@(c*sc); s.C=1j*O@(C*sc)                      # periods now imaginary
        s.err=max(np.abs((s.C).real).max(),np.abs((s.C*tau+2j*np.pi*s.c.sum(1)).real).max())/np.abs(s.C).max()
    def X(s,u,v):
        z=u+v*s.tau; F=s.C[:,None]*z-sum(s.c[:,i][:,None]*Z(z-s.a[i],s.tau) for i in range(4)); return F.real.T
def invert(h,u,v,rng):                                        # centre of inversion: far from the surface -> even shape
    X=h.X(u,v); med=np.median(np.linalg.norm(X-np.median(X,0),axis=1)); best=None
    for _ in range(300):
        p=np.median(X,0)+rng.normal(size=3)*med*1.0; r=np.linalg.norm(X-p,axis=1).min()
        if best is None or r>best[0]: best=(r,p)
    p=best[1]; return lambda uu,vv:(lambda Y:best[0]*Y/(Y*Y).sum(1)[:,None])(h.X(uu,vv)-p)
if __name__=="__main__":
    import sys; sys.path[:0]=['donut','.']; sys.dont_write_bytecode=True
    from torus import TGrid; from flow import energy
    rng=np.random.default_rng(1)
    for tau in(1j,1.5j,.5+.9j):
      for j in(2,3,4):
        ok=0
        for k in range(4):
            a=find(rng,j,tau)
            if a is None: print(tau,j,'none');continue
            h=Halfway(a,j,tau); out=[]
            u=np.linspace(0,1,64,endpoint=False)+.00371; fn=None
            for M in(8,12):
                g=TGrid(M,6*M+4,6*M+4); U,V=g.u/2/np.pi+.0037,g.v/2/np.pi+.0051
                fn=fn or invert(h,U,V,rng); out.append(energy(g,g.fit(fn(U,V)),False)/np.pi)
            print(tau,j,np.round(a,3),'perr %.1e'%h.err,np.round(out,3),flush=True)
