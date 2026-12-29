import sys,numpy as np
P='.';sys.path[:0]=[P+'/certify',P]
sys.dont_write_bytecode=True
from flow import *; from geom import MON,MASK
L=int(sys.argv[1]); nt,nf,NS=int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
o=Grid(L,2*L+8,4*(L+4)); w=(o.w*np.sin(o.th))[:,None]; fit=lambda X:o.B[0].T@(w*X)
x=np.sin(o.th)*np.cos(o.ph);y=np.sin(o.th)*np.sin(o.ph);z=np.cos(o.th)
M=np.stack([x**i*y**j*z**k for i,j,k in MON],1); C=np.load(P+'/certify/falling/cubic.npz')['C']
print('mask ok',all(abs(c*(1-MASK)).max()<1e-9 for c in C))
psi=fit(morin(o.th,o.ph)); C=[fit(M@c) for c in C]
path=[psi+s*C[0]+s*s*C[1]+s**3*C[2] for s in np.linspace(0,1,41)]
print('W/pi',[round(energy(o,c,False)/np.pi,3) for c in path[::8]])
pre=(1/(1.+(o.deg*(o.deg+1.))**2))[:,None]; c=path[-1]
import flow
fr=[]; c1=c
class F(list):
    pass
# record every iterate
for _ in range(400):
    c2,h=lbfgs(o,c1,pre,10,10**9,lam=1.0,stop=4.003)
    path.append(c2); c1=c2
    if h and h[-1]/np.pi<4.003 or len(h)<2: break
print('end W/pi',energy(o,c1,False)/np.pi,'n',len(path))
# nearest round: l=1 part
xyz=fit(np.stack([x,y,z],1)); sel=o.deg==1; A=np.linalg.lstsq(xyz[sel],c1[sel],rcond=None)[0]
U,s,Vt=np.linalg.svd(A); print('sing',s,'det sign',np.linalg.det(U@Vt)); end=xyz@(U@Vt)*s.mean(); end[0]=c1[0]
path.append(end)
g=Grid(L,nt,nf); st=np.sin(g.th);X=np.stack([st*np.cos(g.ph),st*np.sin(g.ph),np.cos(g.th)],1)
T=np.stack([np.cos(g.th)*np.cos(g.ph),np.cos(g.th)*np.sin(g.ph),-st],1);Ph=np.stack([-np.sin(g.ph),np.cos(g.ph),0*st],1)
th=g.th.reshape(nt,nf)[:,0]; dth=np.gradient(th)  # quadrature by Gauss in cos: w/st
wt=(g.w).reshape(nt,nf) # dtheta dphi weights
mj=[9]
def Q(c):
    a=g.B[1]@c;b=g.B[2]@c/st[:,None];N=np.cross(a,b);J=np.linalg.norm(N,axis=1);mj[0]=min(mj[0],J.min()/J.mean())
    F=np.einsum('ni,nj->nij',N/J[:,None],X)+np.einsum('ni,nj->nij',a,T)+np.einsum('ni,nj->nij',b,Ph)
    u,_,v=np.linalg.svd(F); return (u@v).reshape(nt,nf,3,3)
vee=lambda q,d:(lambda m:np.stack([m[...,2,1]-m[...,1,2],m[...,0,2]-m[...,2,0],m[...,1,0]-m[...,0,1]],-1)/2)(np.swapaxes(q,-1,-2)@d)
def seg(c0,c1):
    n=NS; tot=0; big=0
    q=[Q(c0+(c1-c0)*k/(2*n)) for k in range(2*n+1)]
    for k in range(n):
        a,m,b=q[2*k],q[2*k+1],q[2*k+2]; big=max(big,abs(b-a).max())
        dt=b-a; du=np.gradient(m,th,axis=0,edge_order=2); dv=(8*(np.roll(m,-1,1)-np.roll(m,1,1))-(np.roll(m,-2,1)-np.roll(m,2,1)))/(12*2*np.pi/nf)
        W=np.stack([vee(m,dt),vee(m,du),vee(m,dv)],-1); tot+=(wt*np.linalg.det(W)).sum()/8/(2*np.pi**2)
    return tot,big
idx=np.arange(o.th.size).reshape(2*L+8,-1); sig=np.roll(idx[::-1],-(L+4),axis=1).ravel()
R=np.array([[0.,-1,0],[1,0,0],[0,0,1]])
def G(c):
    X=o.B[0]@c; Y=np.empty_like(X); Y[sig]=X@R.T; return fit(Y)
print('sym err Psi',abs(G(psi)-psi).max())
for nm,p in (('f',path),('g',[G(c) for c in path])):
    r=[seg(p[i],p[i+1]) for i in range(len(p)-1)]
    print(nm,'cubic',sum(a for a,_ in r[:40]),'tail',sum(a for a,_ in r[40:]),'maxstep',max(b for _,b in r),'minJ',mj[0],flush=True)
    if nm=='f': If=sum(a for a,_ in r)
    else: Ig=sum(a for a,_ in r)
print('d(e)= f - g =',If-Ig)
