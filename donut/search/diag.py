import sys,pickle,numpy as np
sys.dont_write_bytecode=True
from hold import *
sd,k=int(sys.argv[1]),int(sys.argv[2]); r=pickle.load(open(f'hold{sd}.pkl','rb'))[k]; W0,tau,j,a,p,ends=r; M=16; g=G(M,84); f=G(M,168,.013); ff=G(M,500,.003)
h=Halfway(a,j,tau); c0=start(h,p,g); d,lam,ns=pushdir(h,g,c0); L=qform(h,g,lam,ns); uu,vv=ends_uv(h); size=np.sqrt((g.at(c0)**2).mean()*3)
pt=lambda c:np.array([[b1(M,np.array([u]))[0][0]@c[i]@b1(M,np.array([v]))[0][0] for i in range(3)] for u,v in zip(uu,vv)])
print('tau',tau,'j',j,'size',size,'end images',np.abs(pt(c0)).max(),'normals\n',ns.round(3),'lam',lam.round(3)); X=g.at(c0); q=np.sqrt((X**2).sum(0)); print('min |f| local minima count', sum((q<=np.roll(np.roll(q,a_,1),b_,2-1) if False else (q<=np.roll(q,(a_,b_),(0,1)))) .astype(int) for a_ in(-1,0,1) for b_ in(-1,0,1)).__eq__(9).sum())
for sg in(1,-1):
    c,fr,W1,q1,n1,st=side(h,g,f,c0,d,L,sg,.05); F=[c0]+fr
    P=pt(fr[n1-1]); dd=(ns*P).sum(1); print('side',sg,'sheet offsets',(dd/size).round(3),'q',(lam@dd/size).round(3))
    Ws=[ff.W(x)/np.pi for x in F[::3]]; co=[(ff.normal(x)*ff.normal(y)).sum(0).min() for x,y in zip(F[:-1],F[1:])][::3]; mj=[ff.info(x)['minJ'] for x in F[::3]]
    mid=[ff.W((x+y)/2)/np.pi for x,y in zip(F[:-1],F[1:])]
    print('  superfine peak W %.3f, max mid-frame W %.3f, min normal agreement between saved frames %.2f, min J %.4f'%(max(Ws),max(mid),min(co),min(mj)),'end',classify(g,c), 'L',lmatr(g,c) if 0 else '')
