"""Best mix of the two pushes, its size, the real energy (no series) along it, and a cross-check with the older L=20 computer Hessian direction."""
import sys, os, numpy as np, energy_series as e
e.setQ(); np.set_printoptions(precision=5, suppress=True)
c=92.68593795; s=-8/c
T,_=e.quad(80,60,s,1); T=2*T; print(f"best mix s={s:.6f}, t=1: e^2 coeff/pi {T[2]/np.pi:.8f} (predicted -64/c = {-64/c:.8f}), e^4 coeff/pi {T[4]/np.pi:.1f}")
r=np.linspace(0.01,.999,60); z=(r[:,None]*np.exp(1j*np.linspace(0,2*np.pi,120))).ravel(); z=z[abs(z-e.al)>1e-4]
def vN(z):
    X,n,u,D=e.fields(z,z-e.al); X=np.array([x.c[0][0] for x in X]); n=np.array([x.c[0][0] for x in n]); r2=(X*X).sum(0)
    return u.c[0][0]/r2, n-2*(X*n).sum(0)*X/r2, X/r2
v0,N,Psi=vN(z); print("size: |v0| up to",abs(v0).max()," shape radius about",np.linalg.norm(Psi,axis=0).max()," area radius 3.044 (older run)")
def W(eps):          # shift the base push by eps: exact energy of the pushed shape, from the e^0 term
    old=e.density; tot=0
    def shifted(z,ze,s_,t_,c0=.5): return old(z,ze,s_,t_,c0)
    x=None
    J=e.J; f=e.density
    import types
    src=open(os.path.join(os.path.dirname(os.path.abspath(e.__file__)),"energy_series.py")).read().replace("E1=J([[0.]*6,[1.]+[0.]*5])",f"E1=K({eps!r})")
    m=types.ModuleType("m"); m.__file__=e.__file__; exec(compile(src,"m","exec"),m.__dict__); m.setQ()
    a=m.quad(80,60,s,1)[0][0]
    src2=src.replace(f"E1=K({eps!r})",f"E1=K({-eps!r})"); m2=types.ModuleType("m2"); exec(compile(src2,"m2","exec"),m2.__dict__); m2.setQ()
    return (a+m2.quad(80,60,s,1)[0][0])/np.pi
for eps in (3e-4,6e-4,1e-3,1.5e-3): print(f"real energy at e={eps}: W/pi-16 = {W(eps)-16:+.4e}   series e^2+e^4: {(T[2]*eps**2+T[4]*eps**4)/np.pi:+.4e}",flush=True)
sys.path.insert(0,".."); 
from flow import Grid, legendre
d=np.load("../neg20.npy"); half=np.load("../sweep20_0.001.npz")["c"][0]; L=20
def basis(th,ph):
    P=legendre(L,np.cos(th)); B=[]
    for l in range(L+1):
        for m in range(l+1):
            k=1 if m==0 else 2**.5; B.append(k*P[l,m]*np.cos(m*ph))
            if m: B.append(k*P[l,m]*np.sin(m*ph))
    return np.array(B).T
p=np.array([e.al,1j*e.ga,-e.al,-1j*e.ga]); B=basis(2*np.arctan(abs(p)),np.angle(p)); h=1/3**.5; g=(2/3)**.5
nn=np.array([[-g,0,-h],[0,g,h],[g,0,-h],[0,-g,h]])
a=((B@d)*nn).sum(1); print("older run: four sheets meet within",np.ptp(B@half,axis=0).max(),"; its downhill direction pushes the four sheets by",a," sum",a.sum())
