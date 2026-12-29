exec(open('common.py').read())
import flow,json
def sph(t,p): return np.stack([np.sin(t)*np.cos(p),np.sin(t)*np.sin(p),np.cos(t)],1)
def W(fun,nt):
    x,w=np.polynomial.legendre.leggauss(nt); th=np.arccos(x); nf=2*nt
    t=np.repeat(th,nf); p=np.tile((np.arange(nf)+.5)*2*np.pi/nf,nt); ww=np.repeat(w/np.sin(th),nf)*2*np.pi/nf; h=1e-4
    f=lambda a,b:fun(sph(a,b))
    f0=f(t,p); a,b,c,d=f(t+h,p),f(t-h,p),f(t,p+h),f(t,p-h)
    fu=(a-b)/(2*h); fv=(c-d)/(2*h); fuu=(a-2*f0+b)/h**2; fvv=(c-2*f0+d)/h**2; fuv=(f(t+h,p+h)-f(t+h,p-h)-f(t-h,p+h)+f(t-h,p-h))/(4*h*h)
    N=np.cross(fu,fv); J2=(N*N).sum(1)
    num=(fuu*N).sum(1)*(fv*fv).sum(1)-2*(fuv*N).sum(1)*(fu*fv).sum(1)+(fvv*N).sum(1)*(fu*fu).sum(1)
    return float(np.sum(ww*num**2/(4*J2**2.5))/np.pi)
r=2.1097990658127
r=None
P,F=mesh(6); S=psi(P)
u=np.array([np.cos(np.radians(75)),np.sin(np.radians(75)),0])
r=(S@u)[np.linalg.norm(S-np.outer(S@u,u),axis=1)<0.05].max()
p0=(r+1.0)*u; d0=-p0/(p0@p0); lam=lambda s:(1-s*s)**2
f=lambda s,d:(lambda Q:mob(psi(Q)+mono(Q)@cub(s),d))
print('p0',p0,'r',r)
for s in (0,0.3,-0.3,0.6):
    for nt in (90,140):
        print('s',s,nt,'W',W(f(s,0*d0),nt),'bent',W(f(s,lam(s)*d0),nt))
