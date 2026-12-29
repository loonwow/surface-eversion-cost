"""Certify the whole path. usage: run_all.py start | run_all.py leg K n [first last]   (leg K = straight line node K -> node K+1 cut into n pieces)
Many pieces share the same cell tables, so they are processed together. Writes out/*.json"""
import os, sys, time, json, warnings
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, certify as cy
from certify import *
from multiprocessing import Pool
warnings.filterwarnings("ignore")
HM=1/600.
def setng(n): cy.NG=n; cy.GX,cy.GW=cy.gauss(n)
def work(a):
    """one chunk of cells for all pieces: returns per piece (MW, quad, vals mid, vals rad, cells, failed)"""
    (fc,cu,cv,h),P,RT,tj,ng,budget=a
    if cy.NG!=ng: setng(ng)
    n=len(P); e=8*RHO**(-2*ng)/(1-RHO**-2)*(1+1e-10); MW=np.zeros(n); qd=np.zeros(n); V=[[B(np.array(0j)) for _ in tj] for _ in P]; cnt=np.zeros(n,int); fail=np.zeros(n,bool)
    todo=[(cu,cv,h,np.ones((n,cu.size),bool))]
    while todo:
        cu,cv,h,act=todo.pop()
        if cu.size>96: q=cu.size//2; todo+=[(cu[:q],cv[:q],h[:q],act[:,:q]),(cu[q:],cv[q:],h[q:],act[:,q:])]; continue
        cen,big=tables(fc,cu,cv,h); nod=None; bad=np.zeros_like(act)
        for i,(c0,d) in enumerate(P):
            if fail[i] or not act[i].any(): continue
            M=supcell(cen,big,c0,d,h,RT); ok=(M*(2*h)**2<=budget)&act[i]; bad[i]=act[i]&~ok
            if not ok.any(): continue
            if nod is None: nod,w=nodes(fc,cu,cv,h)
            m,hh=M[ok],h[ok]; MW[i]+=(m*(2*hh)**2).sum()*2; qd[i]+=(m*2*(2*hh)*hh).sum()*e*2; cnt[i]+=ok.sum()
            k=np.repeat(ok,ng*ng); sel={q:(x[k],y[k]) for q,(x,y) in nod.items()} if not ok.all() else nod; ww=w[k]; S=surf(sel,c0,d)
            for j,t in enumerate(tj):
                tb=B(np.array(t),np.array(1e-14*abs(t))); f=[[x+y*tb for x,y in zip(p,q)] for p,q in S]; V[i][j]=V[i][j]+(integrand(*f)*ww).sum()*2.
        g=bad.any(0)
        if g.any():
            small=g&(h/2<HM)
            if small.any(): fail|=bad[:,small].any(1); g&=~small
            if g.any(): c2=split(cu[g],cv[g],h[g]); todo.append(c2+(np.tile(bad[:,g],(1,4)),))
    return MW,qd,np.array([[complex(x.m) for x in v] for v in V]),np.array([[float(x.r) for x in v] for v in V]),cnt,fail
def batch(P,RT,NT,RC,ng,budget,n0=32,procs=4):
    tj=[RC*np.exp(2j*np.pi*(j+.5)/NT) for j in range(NT//2)]; ch=[]
    for fc,cu,cv,h in start(n0):
        for a in range(0,cu.size,128): ch.append((fc,cu[a:a+128],cv[a:a+128],h[a:a+128]))
    with Pool(procs) as p: R=p.map(work,[(c,P,RT,tj,ng,budget) for c in ch],chunksize=1)
    out=[]
    for i in range(len(P)):
        if any(r[5][i] for r in R): out.append(None); continue
        MW=sum(r[0][i] for r in R)*(1+1e-9); qd=sum(r[1][i] for r in R)*(1+1e-9); cells=int(sum(r[4][i] for r in R)); vals=[]
        for j in range(len(tj)):
            v=B(np.array([r[2][i][j] for r in R]),np.array([r[3][i][j] for r in R])).sum(); vals.append(B(v.m,v.r+qd))
        assert np.isfinite(MW) and all(np.isfinite(v.r) for v in vals)
        co,tail=coeffs(vals,MW,RT,NT,RC); out.append(dict(co=co,tail=tail,MW=MW,quad=qd,cells=cells))
    return out
def coeffs(vals,MW,RT,NT,RC):
    co=[]
    for k in range(NT):
        s=B(np.array(0.))
        for j,v in enumerate(vals): x=v*B(np.array(np.exp(-2j*np.pi*k*(j+.5)/NT)),np.array(1e-14)); s=s+B(x.m.real*2,x.r*2)
        al=MW*(RC/RT)**NT/(1-(RC/RT)**NT)*RT**-k                          # sum over m>=1 of |a_{k+m NT}| RC^(m NT)
        s=s*B(np.array(1/NT),np.array(1e-17))*B(np.array(RC**-k),np.array(1e-14*RC**-k)); co.append((float(s.m),float(s.r+al*(1+1e-9))))
    return co,MW*RT**-NT/(1-1/RT)*(1+1e-9)
def startpiece(tau):
    """f_t = Psi + t*tau*N1, |t|<=1, centred AT the halfway shape: W = 16pi + 0*t + a2 t^2 + ..., need a2 + sum_{k>=3}|a_k| < 0"""
    N=np.load(HERE+"/nodes.npz")["c"]*geom.MASK; r=batch([(0*N[1],tau*N[1])],4.,16,1.3,9,.03)[0]
    if r is None: print("start failed",tau); return
    co=r["co"]; rest=sum(abs(a)+e for a,e in co[3:])+r["tail"]; a2=co[2][0]+co[2][1]
    print(f"tau {tau}: W(0)/pi {co[0][0]/np.pi:.9f} +- {co[0][1]/np.pi:.1e}, a1/pi {co[1][0]/np.pi:.2e} +- {co[1][1]/np.pi:.1e}, a2/pi {co[2][0]/np.pi:.8f} +- {co[2][1]/np.pi:.1e}, all higher terms/pi <= {rest/np.pi:.2e}; bound on (W-16pi)/pi at t: {(a2+rest)/np.pi:.6f} t^2 ->",("CERTIFIED below 16pi for 0<t<=1" if a2+rest<0 else "not certified"),r["cells"],flush=True)
    json.dump(dict(tau=tau,bound=(a2+rest)/np.pi,**r),open(HERE+f"/out/start.json","w"))
if __name__=="__main__":
    os.makedirs(HERE+"/out",exist_ok=True); t0=time.time()
    if sys.argv[1]=="start":
        for tau in map(float,sys.argv[2:]): startpiece(tau); print(round(time.time()-t0,1),"s",flush=True)
    else:
        K_,n=int(sys.argv[2]),int(sys.argv[3]); lo,hi=(int(sys.argv[4]),int(sys.argv[5])) if len(sys.argv)>5 else (0,n); 
        N=np.load(HERE+"/nodes.npz")["c"]*geom.MASK; D=N[K_+1]-N[K_]; todo=[(j/n,(j+1)/n) for j in range(lo,hi)]
        P=[(N[K_]+(a+c)/2*D,(c-a)/2*(1+1e-9)*D) for a,c in todo]; NT,ng=(16,8) if K_==0 or 'fine' in sys.argv else (10,6); R=batch(P,3.,NT,1.1,ng,.2)
        for (a,c),r in zip(todo,R):
            if r is None: print(f"leg {K_} [{a:.5f},{c:.5f}] FAILED (needs a shorter piece)",flush=True); continue
            r["upper"]=float(upper(r["co"],r["tail"])[1].max()/np.pi*(1+1e-12)); r["seg"]=(a,c); r["leg"]=K_;  print(f"leg {K_} [{a:.5f},{c:.5f}] W/pi <= {r['upper']:.4f}  err {r['co'][0][1]/np.pi:.1e}+{r['tail']/np.pi:.1e} cells {r['cells']}",flush=True)
        json.dump([r for r in R],open(HERE+f"/out/leg{K_}_{n}_{lo}_{hi}.json","w")); print(round(time.time()-t0,1),"s")
