"""Redo the slides that failed, with a finer grid for the energy itself (n=8M) and a 0.3% coarse/fine agreement gate."""
import sys,glob,pickle,time
from hold2 import *
def label(g,f,c):
    w=f.W(c)/np.pi; v=f.info(c)['vol']
    return (f"e {classify(g,c)}" if w<8 else 'X' if abs(v)>.55 and w<11 else '8O?' if abs(v)<.5 and w<8.8 else '?')+f" W{w:.2f} vol{v:+.2f}"
def slide1(r,sg,M=18,q0=.03,mu=.02,tl=100):
    W0,tau,j,a,p=r[:5]; h=Halfway(a,j,tau); n=8*M; g=G(M,n); f=G(M,int(1.7*n),.013); c0=start(h,p,g); d,lam,ns=pushdir(h,g,c0); size=np.sqrt((g.at(c0)**2).mean()*3); uu,vv=ends_uv(h)
    B=[np.outer(b1(M,np.array([u]))[0][0],b1(M,np.array([v]))[0][0]) for u,v in zip(uu,vv)]; P0=[np.array([np.vdot(b,c0[q]) for q in range(3)]) for b in B]
    s=sg*q0*size; T=[x+l*s*m for x,l,m in zip(P0,lam,ns)]; K=300/size**2; fr=[c0,c0+d*s/2,c0+d*s]
    def obj(x):
        w,G_=g.W(x,True,mu)
        for b,t in zip(B,T): e=np.array([np.vdot(b,x[q]) for q in range(3)])-t; w+=K*e@e; G_=G_+2*K*e[:,None,None]*b
        return w,G_
    c,st=descend(g,f,fr[-1],obj,g.pre,500,fr,maxstep=.02,tol=1e-7,gap=.003,cosmin=.5,stop=lambda w:w<15.9*np.pi,every=2); W1=f.W(c)/np.pi; n1=len(fr); t0=time.time()
    if W1>15.98: return c,fr,n1,f"nohold {W1:.3f} {st}",g,f
    while time.time()-t0<tl:
        E0=f.W(c); c,st=descend(g,f,c,lambda x:g.W(x,True,mu),g.pre,250,fr,maxstep=.04,gap=.003,cosmin=.5,stop=lambda w:w<7.3*np.pi)
        if st!='iters' : break
    fr.append(c); return c,fr,n1,st,g,f
if __name__=="__main__":
    k=int(sys.argv[1]); T=float(sys.argv[2]); t0=time.time(); J=[]
    for fn in sorted(glob.glob('holdc*.pkl')):
        for i,r in enumerate(pickle.load(open(fn,'rb'))):
            for q,sg in enumerate((1,-1)):
                e=r[5][q] if q<len(r[5]) else None
                if e is None or e[8]=='nohold' or e[0]>8.7: J.append((fn,i,r,sg,'e%s'%('+' if 'vol +' in r[5][1-q][3] else '-') if len(r[5])==2 and r[5][1-q][0]<8 else '%.2f'%r[5][1-q][0] if len(r[5])==2 else '-'))
    J.sort(key=lambda x:x[4][0]!='e')
    for m in range(k,len(J),4):
        if time.time()-t0>T: break
        fn,i,r,sg,o=J[m]
        for q0 in(.03,.012):
            c,fr,n1,st,g,f=slide1(r,sg,q0=q0)
            if 'nohold' not in st: break
        Ws=np.array([f.W(x) for x in fr])/np.pi; print(f"{fn[5:-4]}#{i} tau {r[1]:.2f} j{r[2]} side {sg:+d} other={o} | {label(g,f,c)} peak {Ws.max():.3f} after {Ws[n1-1:].max():.2f} {st} {time.time()-t0:.0f}s",flush=True)
        pickle.dump((fn,i,sg,np.array(fr),Ws,n1),open(f"redo_{fn[5:-4]}_{i}_{sg}.pkl",'wb'))
