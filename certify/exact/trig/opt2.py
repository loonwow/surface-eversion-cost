from lib import *
import sys, time
def ev(k,s): return s**k if isinstance(k,(int,float)) else FN[k](s)
FN={}
N=np.load("nodes.npz")["c"]*mask
Mon=lambda p:np.stack([p[:,0]**i*p[:,1]**j*p[:,2]**k for i,j,k in geom.MON],1)
q=np.stack([-P[:,1],P[:,0],-P[:,2]],1); R=np.array([[0,-1,0],[1,0,0],[0,0,1.]])
Smon=np.linalg.lstsq(M,Mon(q),rcond=None)[0]           # monomials(sigma p)=monomials(p) Smon
S=lambda c:(Smon@c)@R
def basis(parity,maxdeg):
    """orthonormal (L2 on sphere) basis of allowed coefficient arrays (36,3)"""
    cols=[]
    for i,m in enumerate(geom.MON):
        for j in range(3):
            if mask[i,j] and sum(m)<=maxdeg:
                c=np.zeros((36,3)); c[i,j]=1
                if parity: c=(c+parity*S(c))/2
                cols.append(c)
    A=np.array([(M@c).ravel() for c in cols]).T/np.sqrt(len(P))
    U,s,Vt=np.linalg.svd(A,full_matrices=False); r=(s>1e-9*s[0]).sum()
    C=np.array(cols).reshape(len(cols),-1)
    return (Vt[:r]/s[:r,None])@C
deg=np.array([sum(m) for m in geom.MON])
def smooth(B):                                        # step scaling: damp high degree
    return np.array([1/(1+((np.repeat(deg,3)*b**2).sum()/(b**2).sum())**2) for b in B])
def lbfgs(fun,x,pre,iters,m=30,tmax=240):
    f,g=fun(x); S_=[];Y=[];t0=time.time()
    for it in range(iters):
        if f<1e-10 or time.time()-t0>tmax: break
        v=g.copy();al=[]
        for s,y in zip(S_[::-1],Y[::-1]): a=s@v/(y@s); al.append(a); v-=a*y
        r=pre*v
        if S_: r*=(S_[-1]@Y[-1])/(Y[-1]@(pre*Y[-1]))
        for (s,y),a in zip(zip(S_,Y),al[::-1]): r+=s*(a-(y@r)/(y@s))
        d=-r; gd=g@d
        if gd>=0: S_,Y=[],[]; d=-pre*g; gd=g@d
        t=1. if S_ else min(1.,.05/(np.abs(d).max()+1e-30))
        while True:
            f1,g1=fun(x+t*d)
            if np.isfinite(f1) and f1<=f+1e-4*t*gd: break
            t/=2
            if t<1e-9: break
        if t<1e-9:
            if not S_: break
            S_,Y=[],[]; continue
        s=t*d;y=g1-g
        if s@y>1e-16: S_.append(s);Y.append(y)
        if len(S_)>m: S_.pop(0);Y.pop(0)
        x,f,g=x+s,f1,g1
    return x,f,it
def run(powers,parities,maxdeg,iters=4000,tmax=200,ns=41,seed_nodes=True,label=""):
    Bs=[basis(p,maxdeg) for p in parities]; sizes=[len(b) for b in Bs]; off=np.cumsum([0]+sizes)
    pre=np.concatenate([smooth(b) for b in Bs])
    coeffs=lambda x:[(x[off[i]:off[i+1]]@Bs[i]).reshape(36,3) for i in range(len(Bs))]
    curve=lambda C,s:sum(c*ev(k,s) for c,k in zip(C,powers))
    # least-squares start: certified polyline, parametrised by energy drop
    ss=[];tg=[]
    for k in range(4):
        for u in np.linspace(0,1,12)[1:]:
            c=(1-u)*N[k]+u*N[k+1]; tg.append(c); ss.append(0)
    Wt=np.array([W(c,G)[0] for c in tg]); ss=np.clip((16-Wt)/(16-Wt[-1]),0,1)**.5; ss=np.maximum.accumulate(ss); ss[:11]=np.maximum(ss[:11],np.linspace(.02,.1,11))
    A=np.concatenate([np.array([(M@b.reshape(36,3)).ravel()*s**k for b in Bs[i] for s in [sv]]) .reshape(len(Bs[i]),-1) if False else np.zeros((0,1)) for i,(k,sv) in enumerate([])]+[np.zeros((0,1))])
    MB=[np.array([(M[::8]@b.reshape(36,3)).ravel() for b in B]) for B in Bs]
    A=np.array([np.concatenate([MB[i]*ev(k,s) for i,k in enumerate(powers)]) for s in ss]).transpose(0,2,1).reshape(-1,off[-1])
    y=np.concatenate([(M[::8]@c).ravel() for c in tg])
    x=np.linalg.lstsq(A,y,rcond=1e-8)[0]
    samples=np.unique(np.concatenate([[.03,.07,.12],np.linspace(0,1,ns)[1:]]))
    def fun(x,end=7.7,cap=15.97):
        C=coeffs(x); f=0; gs=[0]*len(C)
        for s in samples:
            w,mj,g=W(curve(C,s),G,grad=True)
            if not np.isfinite(w) or mj<.012: return np.inf,x*0
            tgt=16-(16-cap)*min(1,(s/.15)**2)
            ex=max(0,w-tgt); dw=2*ex; f+=ex**2
            if s==1: e2=max(0,w-end); f+=10*e2**2; dw+=20*e2
            if dw:
                for i,k in enumerate(powers): gs[i]=gs[i]+dw*ev(k,s)*g
        g=np.concatenate([B@gg.ravel() if not np.isscalar(gg) else np.zeros(len(B)) for B,gg in zip(Bs,gs)])
        return f,g
    warm=None
    for wn in (label+".npz","quart_sym.npz"):
        pass
    x=np.zeros(off[-1]); n1=N[1].ravel(); x[off[0]:off[1]]=np.linalg.lstsq(np.array([(M@b.reshape(36,3)).ravel() for b in Bs[0]]).T,(M@N[1]).ravel(),rcond=None)[0]
    t0=time.time(); it=0
    stages=[15.6,15,14.5,14,13.5,13,12.5,12,11.5,11,10.5,10,9.5,9,8.7,8.4,8.1,7.8,7.6]
    for end in stages:
        x,f,i=lbfgs(lambda x:fun(x,end=end),x,pre,600,tmax=max(5,tmax-(time.time()-t0))); it+=i
        C=coeffs(x); e=W(curve(C,1),G)[0]; print(label,"stage",end,"reached",round(e,3),"loss",f"{f:.1e}",int(time.time()-t0),flush=True)
        if e>end+.4 or time.time()-t0>tmax: break
    if e<8:
        x,f,i=lbfgs(fun,x,pre,1500,tmax=60); it+=i
    C=coeffs(x)
    def check(g,n):
        r=[W(curve(C,s),g) for s in np.linspace(0,1,n)]; w=np.array([a[0] for a in r]); return w, min(a[1] for a in r)
    w,mj=check(F,801)
    print(f"{label}: unknowns {off[-1]} iters {it} loss {f:.2e} | fine check: max W/pi {w.max():.4f} at s={np.argmax(w)/800:.3f}, end {w[-1]:.3f}, immersion margin {mj:.3f}",flush=True)
    np.savez(f"{label}.npz",C=np.array(C),w=w); print(label,"rises:",round(float(np.maximum(np.diff(w),0).sum()),5))
    return C

from math import sin,cos,sinh,cosh,pi,tan
for a in (0.5,0.75,1.0):
    FN[f"sin{a}"]=lambda s,a=a:sin(a*pi*s)/(a*pi); FN[f"cos{a}"]=lambda s,a=a:(1-cos(a*pi*s))/(a*pi)**2*2; FN[f"sin2{a}"]=lambda s,a=a:(sin(2*a*pi*s)/(2*a*pi)-sin(a*pi*s)/(a*pi))
FN["sinh"]=lambda s:sinh(2*s)/sinh(2); FN["cosh"]=lambda s:(cosh(2*s)-1)/(cosh(2)-1)
FN["tan"]=lambda s:tan(1.2*s)/tan(1.2); FN["sec"]=lambda s:(1/cos(1.2*s)-1)/(1/cos(1.2)-1)
from math import atan
FN['at']=lambda s:atan(2*s)/atan(2)
FN['ta']=lambda s:tan(1.2*s)/tan(1.2)-s
CASES={"parab3":([1,2],[-1,1],3),"ell.5_3":(["sin0.5","cos0.5"],[-1,1],3),"ell.75_3":(["sin0.75","cos0.75"],[-1,1],3),"hyp_3":(["sinh","cosh"],[-1,1],3),"tansec_3":(["tan","sec"],[-1,1],3),
"parab5":([1,2],[-1,1],5),"ell.5_5":(["sin0.5","cos0.5"],[-1,1],5),"hyp_5":(["sinh","cosh"],[-1,1],5),
"cubic3":([1,2,3],[-1,1,-1],3),"trig3_3":(["sin0.5","cos0.5","sin20.5"],[-1,1,-1],3)}
CASES.update({"cubicL":([1,2,3],[-1,1,-1],3),"trigL.75":(["sin0.75","cos0.75","sin20.75"],[-1,1,-1],3),"atanL":(["at",2,1],[-1,1,-1],3),"tanL":([1,"sec","ta"],[-1,1,-1],3)})
n=sys.argv[1]; p,par,d=CASES[n]; run(p,par,d,label=n,tmax=450)
