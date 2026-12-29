"""Halfway donuts (4 planar ends, 16 pi) with a symmetry f(sigma z) = R f(z), sigma(z) = eps*conj(z)+c orientation reversing.
If R is a rotation, the two sides of the donut are swapped by R, so sliding down ONE side to an ordinary donut gives a whole flip."""
import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from ends4 import *; from fast import *; from cls2 import classify
import scan4
def fam(rng):
    k=rng.integers(4); q=lambda t:0
    if k<2: tau=1j*rng.uniform(.5,2.) ; eps=1
    else: tau=.5+1j*rng.uniform(.35,1.8); eps=[1,-1][k-2]
    base=1. if eps==1 else (2*tau-1)      # invariant direction
    m=rng.integers(3) ; 
    c=[0,.5,.25][m]*base+(rng.integers(2)*tau/2 if k<2 else 0)
    return tau,eps,c,m==2
def build(y,tau0,eps,c0,o4):
    # y: moves of ends (4 reals or 2), last = change of Im tau
    tau=tau0+1j*y[-1]; r=np.imag(tau)/np.imag(tau0); sc=lambda z: np.real(z)+1j*np.imag(z)*r; c=sc(c0); s=lambda z: eps*np.conj(z)+c
    if o4: a=y[0]+1j*y[1]; A=[a,s(a),s(s(a)),s(s(s(a)))]
    else: a,b=y[0]+1j*y[1],y[2]+1j*y[3]; A=[a,s(a),b,s(b)]
    return np.array(A,complex),tau,s
def R4(A,j,tau):
    pf,c,C,p1,p2=periods(A,j,tau); g11,g12,g22=p1@p1,p1@p2,p2@p2; n=np.sqrt(abs(g11)**2+abs(g22)**2+abs(g12)**2)
    return np.array([pf.real,pf.imag,(g11*np.conj(g22)).imag/n**2,(g12*np.conj(g22+g11)).imag/n**2]),(g11,g12,g22)
def solve(rng):
    tau0,eps,c0,o4=fam(rng); j=int(rng.integers(2,5)); y=np.r_[rng.uniform(-.5,.5,2 if o4 else 4),0.]
    F=lambda y:R4(*(lambda q:(q[0],j,q[1]))(build(y,tau0,eps,c0,o4)))
    for it in range(30):
        r,G_=F(y)
        if not np.isfinite(r).all() or abs(y[-1])>.6*tau0.imag: return None
        if np.abs(r).max()<1e-12: break
        J=np.array([(F(y+1e-6*e)[0]-F(y-1e-6*e)[0])/2e-6 for e in np.eye(len(y))]).T
        if not np.isfinite(J).all(): return None
        s=-np.linalg.pinv(J,rcond=1e-6)@r; y=y+s*min(1,.1/np.abs(s).max())
    if np.abs(r).max()>1e-10: return None
    g11,g12,g22=G_; s=g22/abs(g22); ev=np.linalg.eigvalsh(np.array([[g11/s,g12/s],[g12/s,g22/s]]).real)
    if ev[0]<.005*ev[1]: return None
    A,tau,sg=build(y,tau0,eps,c0,o4)
    d=np.array([A[p]-A[q]+m+n*tau for p in range(4) for q in range(p) for m in range(-3,4) for n in range(-3,4)])
    if abs(d).min()<.1: return None
    h=Halfway(A,j,tau); z=rng.uniform(0,1,40)+rng.uniform(0,1,40)*tau; w=sg(z)
    uv=lambda z:(np.real(z-np.imag(z)/tau.imag*tau),np.imag(z)/tau.imag)
    P,Q=h.X(*uv(z)),h.X(*uv(w)); P-=P.mean(0);Q-=Q.mean(0); T=np.linalg.lstsq(P,Q,rcond=None)[0]; e=np.abs(P@T-Q).max()/np.abs(Q).max()
    return h,tau,j,eps,sg(0),o4,T.T,e
if __name__=="__main__":
    sd=int(sys.argv[1]); LIM=float(sys.argv[2]); rng=np.random.default_rng(sd); t0=time.time(); out=[]; cnt=0
    while time.time()-t0<LIM:
        r=solve(rng)
        if r is None: continue
        h,tau,j,eps,c,o4,T,e=r; cnt+=1; d=np.linalg.det(T); ang=np.degrees(np.arccos(np.clip((np.trace(T)*np.sign(d)-1)/2,-1,1)))
        if e>1e-6 or d<0: 
            if cnt%8==0: print(f"  (skip) tau {tau:.3f} j{j} eps{eps} c{c:.2f} o4 {o4} det {d:+.2f} err {e:.0e}")
            continue
        # keep the symmetry after inversion: centre on the rotation axis
        z=rng.uniform(0,1,30)+rng.uniform(0,1,30)*tau; uv=lambda z:(np.real(z-np.imag(z)/tau.imag*tau),np.imag(z)/tau.imag)
        P,Q=h.X(*uv(z)),h.X(*uv(eps*np.conj(z)+c)); t=(Q-P@T.T).mean(0); w,V=np.linalg.eig(T); ax=np.real(V[:,np.argmin(abs(w-1))]); ax/=np.linalg.norm(ax)
        cen=np.linalg.pinv(np.eye(3)-T)@(t-ax*(ax@t)); scr=ax@t
        X=h.X(scan4.U,scan4.V); p2=scan4.phi2(h,scan4.U,scan4.V); ss=np.linspace(-1,1,161)*np.median(np.linalg.norm(X-cen,axis=1))*3+ax@(np.median(X,0)-cen)
        lr,sb=min(((lambda q:np.log(q.max()/q.min()))(p2/((X-cen-s*ax)**2).sum(1)**2),s) for s in ss)
        out.append((lr,tau,j,eps,c,o4,ang,scr/np.median(np.linalg.norm(X-cen,axis=1)),h,cen+sb*ax,T,ax))
    out.sort(key=lambda r:r[0]); pickle.dump(out[:40],open(f'/tmp/w/sym{sd}.pkl','wb'))
    print(sd,cnt,len(out)); [print(f"  logratio {r[0]:.2f} tau {r[1]:.3f} j{r[2]} eps {r[3]} c {r[4]:.2f} o4 {r[5]} angle {r[6]:.0f} screw {r[7]:.1e}") for r in out[:9]]
