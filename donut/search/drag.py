"""Numerical search, NOT a proof. Drag the ordinary donut e onto the figure-8 donut (8O), keeping it immersed because
bending energy blows up at a crease; record energy along the way.  usage: drag.py seed M mu"""
import sys, time, numpy as np
sys.path[:0]=['donut','.']
sys.dont_write_bytecode=True
from torus import TGrid, tinfo
from flow import energy, total, normals
def etorus(u,v,R=2**.5): return np.stack([(R+np.cos(v))*np.cos(u),(R+np.cos(v))*np.sin(u),np.sin(v)],1)
def eight(th,t,R=1.3,a=.45): r=R+a*np.sin(2*t); return np.stack([r*np.cos(th),r*np.sin(th),1.0*np.sin(t)],1)
# loop M (v) -> m+l , loop L (u) -> +-l or swapped; q-form of Pinkall must match
KINDS={0:lambda u,v:(u+v,v),1:lambda u,v:(-u+v,-v),2:lambda u,v:(u+v,u),3:lambda u,v:(u-v,-v),4:lambda u,v:(u-v,u),5:lambda u,v:(u+v,-v)}
def randrot(rng):
    q=rng.normal(size=4); q/=np.linalg.norm(q); w,x,y,z=q
    return np.array([[1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w)],[2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w)],[2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)]])
def lb(g,c,obj,pre,iters,log,frames,maxstep=.04,m=20,tol=1e-5):
    J,gr=obj(c); S=[];Y=[]; J0=J
    for it in range(iters):
        q=gr.copy(); al=[]
        for s,y in zip(S[::-1],Y[::-1]):
            a=np.sum(s*q)/np.sum(y*s); al.append(a); q-=a*y
        r=pre*q
        if S: r*=np.sum(S[-1]*Y[-1])/np.sum(Y[-1]*pre*Y[-1])
        for (s,y),a in zip(zip(S,Y),al[::-1]): r+=s*(a-np.sum(y*r)/np.sum(y*s))
        d=-r; gd=np.sum(gr*d)
        if gd>=0: S=[];Y=[]; d=-pre*gr; gd=np.sum(gr*d)
        disp=np.linalg.norm(g.B[0]@d,axis=1).max(); t=min(1.,maxstep/disp)
        n0=normals(g,c)
        while True:
            c1=c+t*d; J1,g1=obj(c1)
            if np.isfinite(J1) and J1<=J+1e-4*t*gd and (normals(g,c1)*n0).sum(1).min()>.6: break
            t/=2
            if t<1e-10: return c
        s=t*d; y=g1-gr
        if np.sum(s*y)>1e-14: S.append(s);Y.append(y)
        if len(S)>m: S.pop(0);Y.pop(0)
        dJ=J-J1; c,J,gr=c1,J1,g1
        if it%5==0: frames.append(c.copy())
        if dJ<tol: break
    return c
if __name__=="__main__":
    seed=int(sys.argv[1]); M=int(sys.argv[2]); mu=float(sys.argv[3]); rng=np.random.default_rng(seed); t0=time.time()
    n=6*M+4; g=TGrid(M,n,n); k2=g.deg*(g.deg+1); pre=(1/(1.+k2**2))[:,None]
    kind=seed%6; c=g.fit(etorus(g.u,g.v)); 
    a,b=rng.uniform(0,2*np.pi,2); th,t=KINDS[kind](g.u,g.v); T=eight(th+a,t+b)@randrot(rng).T
    T=g.fit(T); T*=np.linalg.norm(c)/np.linalg.norm(T)
    if seed==0:
        d=rng.normal(size=c.shape)*pre;h=1e-6; print("gradtest",(total(g,c+h*d,mu,False)-total(g,c-h*d,mu,False))/(2*h),np.sum(total(g,c,mu)[1]*d))
    wt=(1+k2)[:,None]          # H1 distance pulls tangents as well
    frames=[c.copy()]
    def procr(c):              # best similarity + parameter shift is left fixed; only rotate/scale target to c
        U,s,V=np.linalg.svd((wt*T).T@c); D=np.diag([1,1,np.sign(np.linalg.det(U@V))]); R=U@D@V
        return T@R
    for lam in np.geomspace(.02,60,28):
        for rep in range(2):
            TT=procr(c)
            def obj(x):
                W,G=total(g,x,mu); e=x-TT
                return W+lam*np.sum(wt*e*e), G+2*lam*wt*e
            c=lb(g,c,obj,pre,250,0,frames)
        E=energy(g,c,False)/np.pi; dist=np.sum(wt*(c-TT)**2)/np.sum(wt*T**2)
        print(f"s{seed} k{kind} lam {lam:8.3f} W/pi {E:8.3f} dist {dist:.4f} frames {len(frames)} {time.time()-t0:.0f}s",flush=True)
        if dist<.01: break
    F=np.array(frames); W=np.array([energy(g,x,False) for x in F])/np.pi
    print(f"RESULT s{seed} k{kind} M{M} reached {dist<.02} dist {dist:.4f} peak {W.max():.3f} at frame {W.argmax()}/{len(W)}",flush=True)
    np.savez(f"/tmp/w/drag{seed}_M{M}.npz",F=F.astype(np.float32),W=W,dist=dist)
