import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from ends4 import *; from fast import *; from cls2 import classify
fn,idx,M,mu=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]); LIM=float(sys.argv[5]); t0=time.time()
r=pickle.load(open(fn,'rb'))[idx]; h=Halfway(r[4],r[3],r[2]); p=r[5]; n=5*M+4; g=G(M,n); f=G(M,2*n,.013)
X=(h.X((g.U/2/np.pi+.0037).ravel(),(g.V/2/np.pi+.0051).ravel())-p).T; Y=(X/(X*X).sum(0)).reshape(3,n,n); c0=g.fit(Y); c0/=np.linalg.norm(c0)/6
W0=g.W(c0)/np.pi; e,vs=lowest(g,c0,g.pre,4,50); d=vs[0]; d=d*.04*np.sqrt((g.at(c0)**2).mean()*3)/np.sqrt((g.at(d)**2).sum(0)).max()
out=[f"{fn}#{idx} tau {r[2]:.2f} j{r[3]} M{M} halfway {W0:.4f} fine {f.W(c0)/np.pi:.4f} low eigs {np.round(e,3)}"]; obj=lambda x:g.W(x,True,mu)
for sg in(1,-1):
    t1=time.time(); fr=[c0,c0+sg*d]; c=fr[-1]
    while time.time()-t1<LIM:
        c,st=descend(g,f,c,obj,g.pre,300,fr,stop=lambda w:w<7.2*np.pi)
        if st!='iters': break
    fr.append(c); W=np.array([f.W(x) for x in fr])/np.pi; i=f.info(c)
    s=f"   side {sg:+d}: {st} end W/pi {W[-1]:.3f} peak {W.max():.4f} minJ {i['minJ']:.3f} vol {i['vol']:+.3f} n {len(fr)} {time.time()-t1:.0f}s "
    if W[-1]<8: s+=classify(g,c)
    out.append(s); np.savez(f"/tmp/w/s2_{fn[:-4]}_{idx}{sg:+d}.npz",F=np.array(fr),W=W)
print("\n".join(out),flush=True)
