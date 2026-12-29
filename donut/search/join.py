"""Connect the far end of the slide to the exact, symmetric figure-8 donut O(theta,t). usage: join.py k"""
import sys,pickle,time; from fast import *; from idn import dbl
fn,i,sg,fr,W,n1=pickle.load(open('redo_500_2_1_-1.pkl','rb')); M=18; g=G(M,144); f=G(M,246,.013); cE=fr[-1]
def O(th,t,R,a,zz=1.): r=R+a*np.sin(2*t); return np.stack([r*np.cos(th),r*np.sin(th),zz*np.sin(t)])
k2=1+g.k2; k=int(sys.argv[1]); t0=time.time(); size=lambda c:np.sqrt((k2*c*c).sum())
def fitrot(T,c): U,s,V=np.linalg.svd(np.einsum('iab,jab->ij',T*k2,c)); Q=U@np.diag([1,1,np.sign(np.linalg.det(U@V))])@V; return np.einsum('ij,iab->jab',Q,T),(s[0]+s[1]+s[2]*np.sign(np.linalg.det(U@V)))
c0=cE.copy(); c0[:,0,0]=0; best=[]
for b in(0,2,-2):
  for s1 in(1,-1):
    for s2 in(1,-1):
      for sh in np.arange(12)*np.pi/6:
        for R,a in((1.,.6),(1.2,.5),(.8,.6)):
          T=g.fit(O(s1*g.U+b*g.V,s2*g.V+sh,R,a)); T,s=fitrot(T,c0); sc=s/size(T)**2; T=T*sc; best.append((size(T-c0)/size(c0),b,s1,s2,round(sh,2),R,a,T))
best.sort(key=lambda x:x[0])
if k==0: print([x[:7] for x in best[:6]])
seen=[];P=[]
for x in best:
    key=(x[1],x[2],x[3],x[4])
    if key not in seen: seen.append(key);P.append(x)
x=P[k]; T=x[7]; c=c0; F=[c]; mu=.02
for lam in np.geomspace(.02,60,26):
    T,s=fitrot(T,c); T=T*(s/size(T)**2)
    def obj(y): w,G_=g.W(y,True,mu); e=y-T; return w+lam*(k2*e*e).sum(),G_+2*lam*k2*e
    c,st=descend(g,f,c,obj,g.pre,150,F,maxstep=.05,gap=.004,cosmin=.5,tol=1e-5)
    dist=size(T-c)/size(c)
    if dist<.04 or time.time()-t0>95: break
Ws=np.array([f.W(y) for y in F])/np.pi; print(k,x[:7],'final dist %.3f lam %.2f W %.2f target W %.2f max W on way %.3f frames %d %.0fs'%(dist,lam,Ws[-1],f.W(T)/np.pi,Ws.max(),len(F),time.time()-t0),flush=True); pickle.dump((x[:7],T,np.array(F),Ws,dist),open(f'join{k}.pkl','wb'))
