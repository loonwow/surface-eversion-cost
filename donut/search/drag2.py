"""Numerical search, NOT a proof. As drag.py but (1) every accepted step is re-measured on a 2x finer grid, and a step is
refused if the two grids disagree (that is how a crease could sneak through); (2) label matchings are listed by height
(largest entry, then sum) and filtered by an exact mod-2 test.  usage: drag2.py seed M mu nmatch"""
import sys, time, numpy as np, itertools
sys.path[:0]=['/tmp/w','donut','.']; sys.dont_write_bytecode=True
from torus import TGrid
from flow import energy,total,normals
from drag import etorus,eight,randrot
def matchings():
    q=lambda x,y:(y+x*y)%2; seen=set(); out=[]
    L=sorted(itertools.product(range(-3,4),repeat=4),key=lambda t:(max(map(abs,t)),sum(map(abs,t)),t[::-1]))
    for a,b,c,d in L:
        if abs(a*d-b*c)!=1 or q(a,c) or q(b,d): continue
        orb={(s*p*a,s*r*b,w*p*c,w*r*d) for s in(1,-1) for p in(1,-1) for r in(1,-1) for w in(1,-1)}
        if orb&seen: continue
        seen|=orb; out.append(max(orb))
    return out
class Stuck(Exception): pass
def lb(g,f,c,obj,pre,iters,frames,maxstep=.05,m=20,tol=2e-5,cosmin=.5,gap=.03):
    J,gr=obj(c); S=[];Y=[]
    for it in range(iters):
        q=gr.copy(); al=[]
        for s,y in zip(S[::-1],Y[::-1]):
            a=np.sum(s*q)/np.sum(y*s); al.append(a); q-=a*y
        r=pre*q
        if S: r*=np.sum(S[-1]*Y[-1])/np.sum(Y[-1]*pre*Y[-1])
        for (s,y),a in zip(zip(S,Y),al[::-1]): r+=s*(a-np.sum(y*r)/np.sum(y*s))
        d=-r; gd=np.sum(gr*d)
        if gd>=0: S=[];Y=[]; d=-pre*gr; gd=np.sum(gr*d)
        t=min(1.,maxstep/np.linalg.norm(g.B[0]@d,axis=1).max()); n0=normals(f,c)
        while True:
            c1=c+t*d; J1,g1=obj(c1)
            if np.isfinite(J1) and J1<=J+1e-4*t*gd and (normals(f,c1)*n0).sum(1).min()>cosmin:
                Wc,Wf=energy(g,c1,False),energy(f,c1,False)
                if abs(Wf-Wc)<gap*Wc: break
            t/=2
            if t<1e-9:
                if S: S=[];Y=[];t=0;break
                return c
        if t==0: 
            d=-pre*gr
            continue
        s=t*d; y=g1-gr
        if np.sum(s*y)>1e-14: S.append(s);Y.append(y)
        if len(S)>m: S.pop(0);Y.pop(0)
        dJ=J-J1; c,J,gr=c1,J1,g1
        if it%4==0: frames.append(c.copy())
        if dJ<tol: break
    return c
if __name__=="__main__":
    seed=int(sys.argv[1]); M=int(sys.argv[2]); mu=float(sys.argv[3]); nm=int(sys.argv[4]); rng=np.random.default_rng(seed); t0=time.time()
    n=6*M+4; g=TGrid(M,n,n); f=TGrid(M,2*n,2*n); k2=g.deg*(g.deg+1); pre=(1/(1.+k2**2))[:,None]; wt=(1+k2)[:,None]
    A=matchings()[seed%nm]
    c=g.fit(etorus(g.u,g.v,R=rng.uniform(1.4,2.2))); a,b=rng.uniform(0,2*np.pi,2)
    T=eight(A[0]*g.u+A[1]*g.v+a,A[2]*g.u+A[3]*g.v+b,R=rng.uniform(1.,1.6),a=rng.uniform(.3,.6))@randrot(rng).T
    T=g.fit(T); T*=np.linalg.norm(c)/np.linalg.norm(T); frames=[c.copy()]
    free=seed%3!=0                      # some runs let the target turn to follow, some keep it fixed
    for lam in np.geomspace(.03,100,30):
        for rep in range(2 if free else 1):
            if free:
                U,s,V=np.linalg.svd((wt*T).T@c); T=T@(U@np.diag([1,1,np.sign(np.linalg.det(U@V))])@V)
            def obj(x):
                W,G=total(g,x,mu); e=x-T
                return W+lam*np.sum(wt*e*e), G+2*lam*wt*e
            c=lb(g,f,c,obj,pre,200,frames)
        E=energy(f,c,False)/np.pi; dist=np.sum(wt*(c-T)**2)/np.sum(wt*T**2)
        print(f"s{seed} A{A} lam {lam:8.3f} W/pi {E:8.3f} dist {dist:.4f} frames {len(frames)} {time.time()-t0:.0f}s",flush=True)
        if dist<.01 or time.time()-t0>400: break
    F=np.array(frames); W=np.array([energy(f,x,False) for x in F])/np.pi
    print(f"RESULT s{seed} A{A} free {free} M{M} reached {dist<.02} dist {dist:.4f} peak {W.max():.3f} min {W.min():.3f} at {W.argmax()}/{len(W)}",flush=True)
    np.savez(f"/tmp/w/b{seed}_M{M}.npz",F=F.astype(np.float32),W=W,dist=dist)
