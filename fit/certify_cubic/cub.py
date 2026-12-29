"""Guaranteed bounds for the CUBIC path f_s = Psi + s C1 + s^2 C2 + s^3 C3, using the four-leg checker (ball.py, certify.py, run_all.py)
with one change: a piece is D0 + t D1 + t^2 D2 + t^3 D3, |t|<=1, not a straight line.  Claims checked per piece s in [m-h, m+h]:
 immersion; W <= U; dW/dt < 0 (energy strictly falls).  Start piece s in [-h,h]: W(s)=W(-s) by the quarter-turn symmetry (checked
 exactly below), W(0)=16pi, so W'(t)/t <= 2 a2 + sum_{k>=4 even} k|a_k| < 0 gives strict fall on (0,h].
usage: cub.py          (writes out/pieces.jsonl, resumes)"""
import os, sys, json, time, warnings
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, certify as cy, run_all as ra, geom
from certify import B, lin, comp, KEY, FAC, K, KM, MONS, TM, comb, DEL, U
warnings.filterwarnings("ignore")
HERE=os.path.dirname(os.path.abspath(__file__))
C=np.load(HERE+"/cubic.npz")["C"]
class Poly:                         # x1 t + x2 t^2 + x3 t^3 ; y*tb is what run_all.work computes
    def __init__(s,x): s.x=x
    def __mul__(s,t): return ((s.x[2]*t+s.x[1])*t+s.x[0])*t
def surf(tab,c0,ds):
    out=[]
    for k,fa in zip(KEY,FAC):
        val=[y*fa for y in comp(tab[k][0]+lin(tab[k][1].m,tab[k][1].r,c0))]
        ls=[[y*fa for y in comp(lin(tab[k][1].m,tab[k][1].r,d))] for d in ds]
        out.append((val,[Poly([l[j] for l in ls]) for j in range(3)]))
    return out
def supcell(cen,big,c0,ds,h,RT):
    dl=DEL*h*(1+1e-12); out=[]; tab={}
    for k in list(cen)+list(big):
        p,M=(cen if sum(k)<K else big)[k]; tab[k]=[p+lin(M.m,M.r,c0)]+[lin(M.m,M.r,d) for d in ds]
    for key,fa in zip(KEY,FAC):
        c=np.zeros((3,len(MONS),4,h.size)); rem=np.zeros((3,h.size))
        for k,fs in tab.items():
            a,e=k[0]-key[0],k[1]-key[1]
            if a<0 or e<0: continue
            mu=(comb(k[0],a)*comb(k[1],e)*fa*dl**(a+e))[:,None]
            for p,f in enumerate(fs):
                sc=RT**p
                if a+e<=KM and sum(k)<K: c[:,MONS.index((a,e)),p]+=(f.m*mu*sc).T; rem+=((f.r*sc+8*U*abs(f.m)*sc)*mu).T
                else: rem+=(f.sup()*sc*mu).T
        out.append([TM(c[j],rem[j]*(1+1e-11)) for j in range(3)])
    fu,fv,a,m,q=out; cr=lambda x,y:[x[1]*y[2]+(x[2]*y[1]).scale(-1.),x[2]*y[0]+(x[0]*y[2]).scale(-1.),x[0]*y[1]+(x[1]*y[0]).scale(-1.)]
    dt=lambda x,y:x[0]*y[0]+x[1]*y[1]+x[2]*y[2]; N=cr(fu,fv); J2=dt(N,N); num=dt(a,N)*dt(fv,fv)+(dt(m,N)*dt(fu,fv)).scale(-2.)+dt(q,N)*dt(fu,fu)
    c0_=J2.c[0,0]; lo=(2*c0_-J2.sup())-1e-12*abs(c0_); n=num.sup()
    return np.where(lo>0,n*n/(4*np.where(lo>0,lo,1.)**2.5)*(1+1e-11),np.inf)
ra.surf=surf; ra.supcell=supcell
RT,NT,RC,NG=3.,20,1.35,9
def shift(m,h):
    C1,C2,C3=C
    return (C1*m+C2*m*m+C3*m**3, (h*(C1+2*C2*m+3*C3*m*m), h*h*(C2+3*C3*m), h**3*C3))
def judge(a,b_,r,start):
    co,tail,MW=r["co"],r["tail"],r["MW"]; x=1/RT
    dtail=MW*x**NT*(NT-(NT-1)*x)/(1-x)**2*(1+1e-9)
    ev=cy.upper(co,tail)[1].max()/np.pi*(1+1e-12)
    end=(sum(c for c,_ in co)+sum(e for _,e in co)+tail)/np.pi
    if start:
        d=2*(co[2][0]+co[2][1])+sum(k*(abs(co[k][0])+co[k][1]) for k in range(4,NT,2))+dtail       # bound on W'(t)/t
    else:
        dco=[(k*co[k][0],k*co[k][1]) for k in range(1,NT)]; d=cy.upper(dco,dtail)[1].max()
    return dict(a=a,b=b_,upper=float(ev),dmax=float(d/np.pi),end=float(end),err=float(co[0][1]/np.pi),tail=float(tail/np.pi),MW=float(MW/np.pi),cells=r["cells"],ok=bool(d<0),start=start)
def run(ivs,start=False,budget=.2,n0=32):
    P=[]
    for a,b_ in ivs:
        m,h=(0.,b_) if start else ((a+b_)/2,(b_-a)/2*(1+1e-9)); P.append(shift(m,h))
    R=ra.batch(P,RT,NT,RC,NG,budget,n0=n0,procs=4)
    return [None if r is None else judge(a,b_,r,start) for (a,b_),r in zip(ivs,R)]
if __name__=="__main__":
    os.makedirs(HERE+"/out",exist_ok=True); F=HERE+"/out/pieces.jsonl"; t0=time.time(); limit=float(sys.argv[1]) if len(sys.argv)>1 else 1e9
    done=[json.loads(l) for l in open(F)] if os.path.exists(F) else []
    H0=1/64
    if not any(r["start"] for r in done):
        r=run([(0.,H0)],start=True,budget=.03)[0]; print("start",r,round(time.time()-t0),flush=True)
        if r is None or not r["ok"]: sys.exit("start failed")
        open(F,"a").write(json.dumps(r)+"\n"); done.append(r)
    def todo_list():
        cover=sorted((r["a"],r["b"]) for r in done); gaps=[]; at=H0
        for a,b_ in cover:
            if b_<=H0: continue
            if a>at: gaps.append((at,a))
            at=max(at,b_)
        if at<1: gaps.append((at,1.))
        return gaps
    stack=[]
    for g0,g1 in todo_list():
        n=int(np.ceil((g1-g0)*128)); e=np.linspace(g0,g1,n+1); stack+=[(float(e[i]),float(e[i+1])) for i in range(n)]
    while stack and time.time()-t0<limit:
        chunk,stack=stack[:8],stack[8:]
        for (a,b_),r in zip(chunk,run(chunk)):
            if r is None or not r["ok"]:
                if b_-a<1/8192: sys.exit(f"cannot certify [{a},{b_}] {r}")
                mid=(a+b_)/2; stack=[(a,mid),(mid,b_)]+stack; print("split",a,b_,None if r is None else r["dmax"],flush=True)
            else: open(F,"a").write(json.dumps(r)+"\n"); done.append(r)
        print(f"covered to {max(b_ for a,b_ in chunk):.4f} pieces {len(done)} left {len(stack)} t={time.time()-t0:.0f}s  last upper {done[-1]['upper']:.5f} dmax {done[-1]['dmax']:.2e} err {done[-1]['err']:.1e} tail {done[-1]['tail']:.1e} MW {done[-1]['MW']:.0f}",flush=True)
    if not stack: print("ALL COVERED")
