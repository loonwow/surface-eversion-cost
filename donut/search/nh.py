import sys,glob,pickle,time
from hold2 import *
R=[(fn,i,r) for fn in sorted(glob.glob('holdc*.pkl')) for i,r in enumerate(pickle.load(open(fn,'rb'))) if len(r[5])==2 and r[5][1][8]=='nohold' and r[5][0][0]<8.6 or r[5][0][8]=='nohold']
k=int(sys.argv[1]); R=[x for x in R if len(x[2][5])==2][:4]; fn,i,r=R[k]; W0,tau,j,a,p,ends=r; h=Halfway(a,j,tau)
for M in(20,30):
    n=5*M+4; g=G(M,n); f=G(M,2*n,.013); c0=start(h,p,g); d,lam,ns=pushdir(h,g,c0); size=np.sqrt((g.at(c0)**2).mean()*3); uu,vv=ends_uv(h)
    B=[np.outer(b1(M,np.array([u]))[0][0],b1(M,np.array([v]))[0][0]) for u,v in zip(uu,vv)]; P0=[np.array([np.vdot(b,c0[q]) for q in range(3)]) for b in B]
    for q0 in(.03,.01):
        s=-q0*size; c=c0+d*s; T=[x+l*s*m for x,l,m in zip(P0,lam,ns)]; Ws=[f.W(c)/np.pi]
        def obj(x,K=300/size**2):
            w,G_=g.W(x,True,.01)
            for b,t in zip(B,T): e=np.array([np.vdot(b,x[q]) for q in range(3)])-t; w+=K*e@e; G_=G_+2*K*e[:,None,None]*b
            return w,G_
        t0=time.time(); c,st=descend(g,f,c,obj,g.pre,600,None,maxstep=.02,tol=1e-9,gap=.05,cosmin=.3,stop=lambda w:w<15.9*np.pi); I=f.info(c)
        print(k,'tau',np.round(tau,2),'M',M,'q0',q0,'W',Ws[0].round(3),'->',round(f.W(c)/np.pi,4),st,'minJ %.4f'%I['minJ'],'gradnorm %.1e'%np.sqrt(np.vdot(obj(c)[1],g.pre*obj(c)[1])),'%.0fs'%(time.time()-t0),flush=True)
