import numpy as np, geom
G=geom.FloatGrid(20); F=geom.FloatGrid(44)
mask=geom.MASK
# orthonormalised basis of the 36 sphere polynomials
rng=np.random.default_rng(1); P=rng.normal(size=(4000,3)); P/=np.linalg.norm(P,axis=1)[:,None]
M=np.stack([P[:,0]**i*P[:,1]**j*P[:,2]**k for i,j,k in geom.MON],1)
def W(c,g=G,grad=False):
    """W/pi, immersion margin, gradient"""
    T=0; mj=9; A=0; D=[]
    for w,psi,B,ar in g.d:
        f=psi+np.einsum("dnk,kj->djn",B,c)
        fu,fv,a,b,d=f[1].T,f[2].T,2*f[3].T,f[4].T,2*f[5].T
        N=np.cross(fu,fv); J=np.sqrt((N*N).sum(1)); E=(fu*fu).sum(1);Ff=(fu*fv).sum(1);H=(fv*fv).sum(1)
        e=(a*N).sum(1);ff=(b*N).sum(1);h=(d*N).sum(1); num=e*H-2*ff*Ff+h*E
        T+=2*np.sum(w*num**2/4/J**5); A+=2*np.sum(w*J); mj=min(mj,(J/ar).min())
        D.append((w,B,fu,fv,a,b,d,N,J,E,Ff,H,e,ff,h,num))
    if not grad: return T/np.pi, mj/(A/4/np.pi)
    gr=0
    for w,B,fu,fv,a,b,d,N,J,E,Ff,H,e,ff,h,num in D:
        q=(num/(2*J**5))[:,None]; w=w[:,None]
        gN=q*(H[:,None]*a-2*Ff[:,None]*b+E[:,None]*d)-(1.25*num**2/J**7)[:,None]*N
        gu=2*q*(h[:,None]*fu-ff[:,None]*fv)+np.cross(fv,gN); gv=2*q*(e[:,None]*fv-ff[:,None]*fu)+np.cross(gN,fu)
        for k,x in zip((1,2,3,4,5),(gu,gv,2*q*H[:,None]*N,-2*q*Ff[:,None]*N,2*q*E[:,None]*N)):
            gr=gr+B[k].T@(w*x)
    return T/np.pi, mj/(A/4/np.pi), 2*gr/np.pi*mask
