import sys,pickle,time; from fast import *
k=int(sys.argv[1]); src,q=sys.argv[2],float(sys.argv[3]); t0=time.time(); rng=np.random.default_rng(k)
fn,i,sg,fr,W,n1=pickle.load(open(src,'rb')); idx=np.flatnonzero((W<q)&(np.arange(len(W))>n1))[0]; M=16; g=G(M,112); f=G(M,192,.013); lo=G(M,40)
g18=G(28,224); cE=g.fit(G(28,112).at(fr[idx])); cE[:,0,0]=0; k2=1+g.k2; size=lambda c:np.sqrt((k2*c*c).sum()); cE/=size(cE)/8
def O(g,s1,s2,b,sh,R,a,zz): th,t=s1*g.U+b*g.V,s2*g.V+sh; r=R+a*np.sin(2*t); return np.stack([r*np.cos(th),r*np.sin(th),zz*np.sin(t)])
def fitrot(T,c): U,s,V=np.linalg.svd(np.einsum('iab,jab->ij',T*k2,c)); D=np.diag([1,1,np.sign(np.linalg.det(U@V))]); return np.einsum('ij,iab->jab',U@D@V,T),(s*np.diag(D)).sum()
def score(T,c): R_,s=fitrot(T,c); return s/size(T)/size(c)          # correlation, 1 = same shape
def mob(c,b): X=g.at(c); x2=(X*X).sum(0); Y=(X-b[:,None,None]*x2)/(1-2*np.einsum('i,iab->ab',b,X)+b@b*x2); y=g.fit(Y); y[:,0,0]=0; return y
shp=[(1.,.6,1.),(1.2,.5,1.),(1.,.45,1.),(.9,.4,1.1)]; OPT=[(s1,s2,b,sh,sp) for s1 in(1,) for s2 in(1,-1) for b in(0,2,-2) for sh in np.arange(12)*np.pi/6 for sp in shp]
Ts=[g.fit(O(g,s1,s2,b,sh,*sp)) for s1,s2,b,sh,sp in OPT]
for T in Ts: T[:,0,0]=0
def bestT(c): S=[score(T,c) for T in Ts]; m=int(np.argmax(S)); return S[m],m
rad=np.sqrt((g.at(cE)**2).sum(0)).max(); b=np.zeros(3); cur,m=bestT(cE); s=.25/rad
for _ in range(60):
    b2=b+rng.normal(size=3)*s
    if np.linalg.norm(b2)*rad>.8: continue            # keeps the pole outside the surface: a harmless deformation
    y=mob(cE,b2); v,m2=bestT(y)
    if v>cur: cur,m,b=v,m2,b2
    else: s*=.97
F=[mob(cE,b*x) for x in np.linspace(0,1,9)]; c=F[-1]; c1=c.copy(); print(k,'start W %.2f'%(f.W(cE)/np.pi),'mobius max W %.3f'%(max(f.W(x) for x in F)/np.pi),'corr %.3f'%cur,OPT[m],'target W %.2f'%(f.W(Ts[m])/np.pi),'%.0fs'%(time.time()-t0),flush=True)
F=[c]; mu=.02; dist=9; T=Ts[m]
for lam in np.geomspace(float(sys.argv[4]),float(sys.argv[4])*60,16):
    T,s=fitrot(T,c); T=T*(s/size(T)**2)
    if lam<1.:                                                  # let the parametrisation shift re-match while loose
        v,m2=bestT(c)
        if OPT[m2][1:3]==OPT[m][1:3] and m2!=m: m=m2; T,s=fitrot(Ts[m],c); T=T*(s/size(T)**2)
    def obj(y): w,G_=g.W(y,True,mu); e=y-T; return w+lam*(k2*e*e).sum(),G_+2*lam*k2*e
    c,st=descend(g,f,c,obj,g.pre,200,F,maxstep=.06,gap=.006,cosmin=.4,tol=1e-4); dist=size(T-c)/size(c); print("  ",k,"lam %.2f W %.2f dist %.3f %s minJ %.4f"%(lam,f.W(c)/np.pi,dist,st,g.info(c)["minJ"]),flush=True)
    if dist<.03 or time.time()-t0>75: break
Ws=np.array([f.W(y) for y in F])/np.pi; print(k,OPT[m],'final dist %.3f lam %.2f W %.2f target W %.2f max W on way %.3f frames %d %.0fs'%(dist,lam,Ws[-1],f.W(T)/np.pi,Ws.max(),len(F),time.time()-t0),flush=True); pickle.dump((src,idx,b,OPT[m],T,np.array(F),Ws,dist),open(f'joinb{k}.pkl','wb'))
