"""Fast torus Willmore energy (tensor-product Fourier basis). c has shape (3,K,K), K=2M+1. Numerical, NOT a proof."""
import numpy as np
def b1(M,x):
    m=np.arange(1,M+1); a=np.outer(x,m); C,S=np.cos(a),np.sin(a); s=1/np.sqrt(np.pi); o=np.full((len(x),1),1/np.sqrt(2*np.pi)); z=0*o
    return np.hstack([o,s*C,s*S]),np.hstack([z,-s*m*S,s*m*C]),np.hstack([z,-s*m*m*C,-s*m*m*S])
def cr(a,b): return np.stack([a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]])
class G:
    def __init__(s,M,n,off=0.):
        s.M,s.n=M,n; s.x=2*np.pi*np.arange(n)/n+off; s.b=b1(M,s.x); s.w=(2*np.pi/n)**2; m=np.r_[0,np.arange(1,M+1),np.arange(1,M+1)]
        s.k2=(m[:,None]**2+m[None]**2).astype(float); s.pre=1/(1+s.k2**2); s.U,s.V=np.meshgrid(s.x,s.x,indexing='ij')
    def at(s,c,i=0,j=0): return s.b[i]@c@s.b[j].T
    def ad(s,F,i=0,j=0): return s.b[i].T@F@s.b[j]*s.w
    def fit(s,F): return s.ad(F)
    def d(s,c):
        L=[b@c for b in s.b]; B=[b.T for b in s.b]; return L[0]@B[0],L[1]@B[0],L[0]@B[1],L[2]@B[0],L[1]@B[1],L[0]@B[2]
    def normal(s,c): N=cr(s.at(c,1,0),s.at(c,0,1)); return N/np.sqrt((N*N).sum(0))
    def W(s,c,grad=False,mu=0.):
        _,fu,fv,fuu,fuv,fvv=s.d(c); N=cr(fu,fv); J2=(N*N).sum(0); J=np.sqrt(J2)
        E,F,Q=(fu*fu).sum(0),(fu*fv).sum(0),(fv*fv).sum(0); e,f,h=(fuu*N).sum(0),(fuv*N).sum(0),(fvv*N).sum(0)
        num=e*Q-2*f*F+h*E; J5=J2*J2*J; W=s.w*np.sum(num**2/(4*J5))
        if mu:
            A=s.w*J.sum(); I=s.w*(1/J).sum(); D=.5*np.sum(s.k2*c*c); q=1/(4*np.pi)**2; tot=W+mu*(D/A+q*A*I)
        else: tot=W
        if not grad: return tot
        a=num/(2*J5); gN=a*(Q*fuu-2*F*fuv+E*fvv)-1.25*num**2/(J5*J2)*N
        if mu: gN=gN+mu*((-D/A**2+q*I-q*A/J2)/J)*N
        gu=2*a*(h*fu-f*fv)+cr(fv,gN); gv=2*a*(e*fv-f*fu)+cr(gN,fu)
        g=s.ad(gu,1,0)+s.ad(gv,0,1)+s.ad(a*Q*N,2,0)+s.ad(-2*a*F*N,1,1)+s.ad(a*E*N,0,2)
        if mu: g=g+mu*s.k2*c/A
        return tot,g
    def info(s,c):
        f=s.at(c); N=cr(s.at(c,1,0),s.at(c,0,1)); J=np.sqrt((N*N).sum(0)); A=s.w*J.sum(); cen=(f*J).sum((1,2))*s.w/A
        return dict(vol=s.w*((f-cen[:,None,None])*N).sum()/3/A**1.5*6*np.sqrt(np.pi),minJ=J.min()/J.mean(),area=A)
def descend(g,f,c,obj,pre,iters,frames=None,maxstep=.05,m=20,tol=1e-6,cosmin=.6,gap=.02,stop=None,every=4):
    """L-BFGS; each step refused unless normals turn little everywhere (no crease) and coarse/fine grids agree."""
    J,gr=obj(c); S=[];Y=[];R=[]; n0=f.normal(c); fails=0
    for it in range(iters):
        q=gr.copy(); al=[]
        for s,y,r0 in zip(S[::-1],Y[::-1],R[::-1]): a=r0*np.vdot(s,q); al.append(a); q-=a*y
        r=pre*q
        if S: r*=np.vdot(S[-1],Y[-1])/np.vdot(Y[-1],pre*Y[-1])
        for s,y,r0,a in zip(S,Y,R,al[::-1]): r+=s*(a-r0*np.vdot(y,r))
        d=-r; gd=np.vdot(gr,d)
        if gd>=0: S=[];Y=[];R=[]; d=-pre*gr; gd=np.vdot(gr,d)
        size=np.sqrt((g.at(c)**2).mean()*3); t=min(1.,maxstep*size/np.sqrt((g.at(d)**2).sum(0)).max()); ok=False
        while t>1e-9:
            c1=c+t*d; J1,g1=obj(c1)
            if np.isfinite(J1) and J1<=J+1e-4*t*gd:
                n1=f.normal(c1)
                if (n1*n0).sum(0).min()>cosmin:
                    Wc,Wf=g.W(c1),f.W(c1)
                    if abs(Wf-Wc)<gap*Wc: ok=True;break
            t/=2
        if not ok:
            if S: S=[];Y=[];R=[];continue
            return c,'stuck'
        s=t*d; y=g1-gr; sy=np.vdot(s,y)
        if sy>1e-14: S.append(s);Y.append(y);R.append(1/sy)
        if len(S)>m: S.pop(0);Y.pop(0);R.pop(0)
        dJ=J-J1; c,J,gr,n0=c1,J1,g1,n1
        if frames is not None and it%every==0: frames.append(c.copy())
        if stop and stop(Wf): return c,'stop'
        if dJ<tol: return c,'flat'
    return c,'iters'
def lowest(g,c,pre,k=1,its=60,mu=0.,seed=0,h=1e-5):
    """lowest eigenpairs of the Hessian in the pre^-1 metric, plain Lanczos with full reorthogonalisation"""
    sp=np.sqrt(pre); H=lambda x:sp*(g.W(c+h*sp*x,True,mu)[1]-g.W(c-h*sp*x,True,mu)[1])/(2*h)
    v=np.random.default_rng(seed).normal(size=c.shape); v/=np.linalg.norm(v); V=[v]; T=np.zeros((its,its))
    for i in range(its):
        w=H(V[i])
        for r in range(2):
            for j,x in enumerate(V): a=np.vdot(x,w); w=w-a*x; T[j,i]+=a if j<its else 0
        b=np.linalg.norm(w)
        if i+1<its: V.append(w/b)
    T=(T+T.T)/2; T=np.triu(np.tril(T,1),-1)
    A=np.zeros((its,its))
    for i in range(its): A[i,i]=T[i,i]
    HV=[H(x) for x in V]; A=np.array([[np.vdot(x,y) for y in HV] for x in V]); e,U=np.linalg.eigh((A+A.T)/2)
    return e[:k],[sp*sum(U[i,j]*V[i] for i in range(its)) for j in range(k)]
if __name__=="__main__":
    import time; M=14; g=G(M,72); f=G(M,144,.01); rng=np.random.default_rng(0)
    R=2**.5; X=np.stack([(R+np.cos(g.V))*np.cos(g.U),(R+np.cos(g.V))*np.sin(g.U),np.sin(g.V)]); c=g.fit(X); print(g.W(c)/np.pi,2*np.pi,g.info(c))
    c=c+rng.normal(size=c.shape)*g.pre*.1; d=rng.normal(size=c.shape)*g.pre; h=1e-6
    print((g.W(c+h*d,mu=.3)-g.W(c-h*d,mu=.3))/(2*h),np.vdot(g.W(c,True,.3)[1],d))
    t=time.time(); [g.W(c,True,.3) for _ in range(50)]; print((time.time()-t)/50); t=time.time(); [f.W(c) for _ in range(20)]; print((time.time()-t)/20)
