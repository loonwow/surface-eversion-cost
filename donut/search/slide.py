"""From an exact 16pi halfway donut slide downhill to both sides. usage: slide.py pkl idx M mu pert_seed"""
import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
sys.path[:0]=['/tmp/w','donut','.']
from ends4 import *; from torus import TGrid,tinfo; from flow import energy,total,normals; from drag2 import lb; from cls import *
fn,idx,M,mu,ps=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]); t0=time.time(); LIM=float(sys.argv[6]) if len(sys.argv)>6 else 55
r=pickle.load(open(fn,'rb'))[idx]; h=Halfway(r[4],r[3],r[2]); p=r[5]
n=5*M+6; g=TGrid(M,n,n); f=TGrid(M,2*n,2*n)
X=h.X(g.u/2/np.pi+.0037,g.v/2/np.pi+.0051)-p; Y=X/(X*X).sum(1)[:,None]; Y/=np.sqrt((Y*Y).mean()); c0=g.fit(Y)
k2=g.deg*(g.deg+1); pre=(1/(1.+k2**2))[:,None]; rng=np.random.default_rng(ps); d=rng.normal(size=c0.shape)*pre*(k2[:,None]>0)
d*=.03/np.abs(g.B[0]@d).max(); obj=lambda x: total(g,x,mu)
print(f"{fn}#{idx} tau {r[2]:.2f} j{r[3]} halfway W/pi coarse {energy(g,c0,False)/np.pi:.4f} fine {energy(f,c0,False)/np.pi:.4f}",flush=True); ends=[]
for sg in(1,-1):
    t1=time.time(); fr=[c0,c0+sg*d]; c=fr[-1]
    while time.time()-t1<LIM:
        E0=energy(f,c,False); c=lb(g,f,c,obj,pre,40,fr,maxstep=.06,gap=.02,tol=1e-6); E=energy(f,c,False)
        if E/np.pi<7.4 or E0-E<1e-4: break
    fr.append(c); W=np.array([energy(f,x,False) for x in fr])/np.pi; i=tinfo(f,c); s=f"   side {sg:+d}: end W/pi {W[-1]:.3f} peak {W.max():.4f} vol {i['vol']:+.3f} minJ {i['minJ']:.3f} n {len(fr)} {time.time()-t1:.0f}s"
    if W[-1]<8:
        L=lmat(g,c); Li=np.round(L).astype(int); s+=f" L {Li.tolist()} err {abs(L-Li).max():.2f} left/right {meridian(Li)}"
    print(s,flush=True); np.savez(f"/tmp/w/sl_{fn[:-4]}_{idx}_{M}_{ps}{sg:+d}.npz",F=np.array(fr).astype(np.float32),W=W)
