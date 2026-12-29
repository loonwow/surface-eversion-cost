"""Find a candidate path (ordinary floating point, NOT a proof): surfaces f = Psi + polynomial of degree <= L on the sphere,
from the exact 16pi halfway shape Psi (offset 0) to energy < 7.5pi. Keeps the 2-fold symmetry f(-x,-y,z) = (-f1,-f2,f3).
usage: path.py L [lam]"""
import sys, os, time, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from flow import Grid, morin
L=int(sys.argv[1]); lam=float(sys.argv[2]) if len(sys.argv)>2 else .3; sgn=1; t0=time.time()
def msof(L): return np.array([0 if m==0 else m for l in range(L+1) for m in range(l+1) for _ in range(1 if m==0 else 2)])
ms=msof(L)
def psi_der(g):
    # derivatives of Psi in (theta,phi): fit by a high-degree expansion, plenty for a candidate
    LL=44; G=Grid(LL,2*LL+6,4*LL+8); X=morin(G.th,G.ph); w=(G.w*np.sin(G.th))[:,None]; c=G.B[0].T@(w*X); h=Grid(LL,g[0],g[1])
    return [B@c for B in h.B]
class Prob:
    def __init__(s,L,nt,nf): s.g=Grid(L,nt,nf); s.P=psi_der((nt,nf)); k=(s.g.ph<np.pi-1e-9); s.k=k; s.B=[b[k] for b in s.g.B]; s.P=[p[k] for p in s.P]; s.w=2*s.g.w[k]; s.th=s.g.th[k]
    def parts(s,c,lam,grad=True):
        fu,fv,fuu,fuv,fvv=[p+B@c for p,B in zip(s.P[1:],s.B[1:])]
        N=np.cross(fu,fv); J=np.linalg.norm(N,axis=1); E=(fu*fu).sum(1);F=(fu*fv).sum(1);G=(fv*fv).sum(1)
        e=(fuu*N).sum(1);f=(fuv*N).sum(1);h=(fvv*N).sum(1); num=e*G-2*f*F+h*E; W=np.sum(s.w*num**2/(4*J**5))
        st=np.sin(s.th); A=np.sum(s.w*J); D=.5*np.sum(s.w*(st*E+G/st)); I=np.sum(s.w*st*st/J); q=1/(4*np.pi)**2; T=W+lam*(D/A+q*A*I)
        s.minJ=(J/st).min()/(A/4/np.pi)
        if not grad: return W,T
        a=(num/(2*J**5))[:,None]; w=s.w[:,None]
        gN=a*(G[:,None]*fuu-2*F[:,None]*fuv+E[:,None]*fvv)-(1.25*num**2/J**7)[:,None]*N+(lam*(-D/A**2+q*I-q*A*st*st/J**2)/J)[:,None]*N
        gu=2*a*(h[:,None]*fu-f[:,None]*fv)+np.cross(fv,gN)+lam/A*st[:,None]*fu; gv=2*a*(e[:,None]*fv-f[:,None]*fu)+np.cross(gN,fu)+lam/A*fv/st[:,None]
        d=[gu,gv,a*G[:,None]*N,-2*a*F[:,None]*N,a*E[:,None]*N]
        return W,T,sum(B.T@(w*x) for B,x in zip(s.B[1:],d))*mask
mask=np.stack([ms%2==1,ms%2==1,ms%2==0],1).astype(float)
P=Prob(L,64,128); deg=P.g.deg; S=(1/(1.+(deg*(deg+1.))**2))[:,None]
fine=Prob(L,110,220)
idx=np.flatnonzero(mask.ravel()); n=len(idx); Sr=np.sqrt(S*np.ones((1,3))).ravel()[idx]
def vec(x): c=np.zeros(mask.size); c[idx]=Sr*x; return c.reshape(mask.shape)
def grad(x,lam=0.): r=P.parts(vec(x),lam); return Sr*r[2].ravel()[idx]
print(f"L={L} unknowns {n}: Psi W/pi {P.parts(vec(np.zeros(n)),0,False)[0]/np.pi:.8f} |grad| {np.linalg.norm(grad(np.zeros(n))):.1e}")
H=np.zeros((n,n)); h=1e-3
for j in range(n): e=np.zeros(n); e[j]=h; H[:,j]=(grad(e)-grad(-e))/(2*h)
ev,V=np.linalg.eigh((H+H.T)/2); print("lowest bends",ev[:4].round(5)); x=V[:,0]; x*=np.sign(x[np.argmax(abs(x))])
for t in (.05,.1,.2,.3,.4,.6): print("  straight push",t,"(W-16pi)/pi",(P.parts(vec(t*x),0,False)[0])/np.pi-16, "minJ",P.minJ)
def lbfgs(c,lam,stop,iters,frames):
    W,T,g=P.parts(c,lam); SS=[];Y=[]
    for it in range(iters):
        q=g.copy(); al=[]
        for s,y in zip(SS[::-1],Y[::-1]): a=(s*q).sum()/(y*s).sum(); al.append(a); q-=a*y
        r=S*q
        if SS: r*=(SS[-1]*Y[-1]).sum()/(Y[-1]*S*Y[-1]).sum()
        for (s,y),a in zip(zip(SS,Y),al[::-1]): r+=s*(a-(y*r).sum()/(y*s).sum())
        d=-r; gd=(g*d).sum()
        if gd>=0: SS=[];Y=[];d=-S*g;gd=(g*d).sum()
        t=min(1.,.04/abs(d).max())
        while True:
            c1=c+t*d; W1,T1,g1=P.parts(c1,lam)
            if np.isfinite(T1) and T1<=T+1e-4*t*gd: break
            t/=2
            if t<1e-10: return c
        s=t*d;y=g1-g
        if (s*y).sum()>1e-14: SS.append(s);Y.append(y)
        if len(SS)>25: SS.pop(0);Y.pop(0)
        c,W,T,g=c1,W1,T1,g1; frames.append((W,c.copy(),P.minJ))
        if W/np.pi<stop: break
    return c
frames=[(16*np.pi,vec(np.zeros(n)),0)]; x0=vec(.2*x); frames.append((P.parts(x0,0,False)[0],x0,P.minJ))
c=lbfgs(x0,0.,15.,300,frames); print("stage1",len(frames),frames[-1][0]/np.pi,frames[-1][2])
c=lbfgs(c,lam,7.5,2500,frames); Ws=np.array([f[0] for f in frames])/np.pi
print(f"RESULT L={L} lam={lam}: steps {len(frames)} end {Ws[-1]:.4f} max after start {Ws[1:].max():.6f} minJ {min(f[2] for f in frames[1:]):.4f}; fine-grid end {fine.parts(c,0,False)[0]/np.pi:.4f} fine-coarse gap {max(abs(fine.parts(f[1],0,False)[0]/np.pi-f[0]/np.pi) for f in frames[1::20]):.1e}  {time.time()-t0:.0f}s")
np.savez(f"/tmp/t/path{L}.npz",W=Ws,c=np.array([f[1] for f in frames]),x=vec(x))
