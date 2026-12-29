"""Second, separate derivation of the two numbers in W = 16pi + pi e^2 (92.6859 s^2 + 16 s t).
(A) Uniform push = parallel surface. dA_e = (1-2He+Ke^2)dA and H_e = (H-Ke)/(1-2He+Ke^2), so W(e) = int (H-Ke)^2/(1-2He+Ke^2) dA and
    the e^2 coefficient is int (4H^4-5H^2K+K^2) dA = int (4H^2-K)(H^2-K) dA = 1/4 int (k1-k2)^2 (k1^2+k1k2+k2^2) dA >= 0.
(B) Cross term = d/ds of the first variation int (Lap H + 2H(H^2-K)) v0 dA along the parallel surfaces Psi + s n.
Nothing here uses the soap film second-variation formula or the power-series code. Grid: cylinder rho, theta (w = exp(rho+i theta)); 8th order
differences in rho, FFT in theta."""
import sys,numpy as np
sys.path.insert(0,sys.argv[2]); import energy_series as es; es.setQ()
c1=[4/5,-1/5,4/105,-1/280]; c2=[8/5,-1/5,8/315,-1/560]
def run(h,M,L=9.):
    r=np.arange(-L-8*h,L+8.5*h,h)+.37*h; th=2*np.pi*(np.arange(M)+.5)/M; R,T=np.meshgrid(r,th,indexing='ij'); z=np.exp(R+1j*T)
    D=z**4+2*np.sqrt(3)*z**2-1; X=np.array([(1j*(z**3-z)/D).real,((z**3+z)/D).real,(.5j*(z**4+1)/D).real+.5]); f=X/(X**2).sum(0)
    K_=np.fft.fftfreq(M,1/M); s=lambda g,k:g[...,4+k:g.shape[-2]-4+k,:]
    dr=lambda g:sum(c*(s(g,k+1)-s(g,-k-1)) for k,c in enumerate(c1))/h
    drr=lambda g:(-205/72*s(g,0)+sum(c*(s(g,k+1)+s(g,-k-1)) for k,c in enumerate(c2)))/h**2
    dt=lambda g,p=1:np.fft.ifft(np.fft.fft(g,axis=-1)*(1j*K_)**p,axis=-1).real
    dot=lambda p,q:(p*q).sum(0); ft=dt(f); a,b=dr(f),s(ft,0); n=np.cross(a,b,axis=0); J=np.sqrt(dot(n,n)); n/=J
    lam=(dot(a,a)+dot(b,b))/2; conf=max(abs(dot(a,b)/lam).max(),abs((dot(a,a)-dot(b,b))/lam).max())
    l,m,k=dot(drr(f),n),dot(dr(ft),n),dot(s(dt(f,2),0),n); H=(l+k)/2/lam; K=(l*k-m*m)/lam**2; w=lam*h*2*np.pi/M
    A=((4*H**4-5*H*H*K+K*K)*w).sum()/np.pi; W0=(H*H*w).sum()/np.pi; e1=((H**3-H*K)*2*w).sum()/np.pi; kk=(K*w).sum()/np.pi
    zi=z[4:-4]; ok=abs(zi)<=1                               # v0 from the closed form; outside by its symmetry
    zz=np.where(ok,zi,1j/np.conj(np.where(ok,1,zi))); X_,n_,u_,_=es.fields(zz,zz-es.al); r2=sum(x.c[0][0]**2 for x in X_); v=u_.c[0][0]/r2
    r2o=s((X**2).sum(0),0); v=np.where(ok,v,v)              # |X(sigma z)|=|X(z)|, u0(sigma z)=u0(z)
    nn=np.array([x.c[0][0] for x in n_]); Xx=np.array([x.c[0][0] for x in X_]); N=nn-2*dot(Xx,nn)*Xx/r2; sg=np.sign(dot(N,n))[ok]
    # orientation of v0's normal against n here
    orient=1 if (sg>0).all() else (-1 if (sg<0).all() else 0)
    # metric of the parallel surface: g_e = g - 2 e h + e^2 (h g^-1 h)
    def grad(e):                                              # int (Lap H + 2H(H^2-K)) v dA on Psi + e n
        q=1-2*H*e+K*e*e; He=(H-K*e)/q; Ke=K/q
        a11,a12,a22=lam-e*l,-e*m,lam-e*k                      # f_e derivative matrix (I - e S) times sqrt metric
        E=(a11**2+a12**2)/lam; F=a12*(a11+a22)/lam; G=(a12**2+a22**2)/lam; j=np.sqrt(E*G-F*F)
        Hr,Ht=dr(He),s(dt(He),0); E,F,G,j2=[s(x,0) for x in (E,F,G,j)]
        P=(G*Hr-F*Ht)/j2; Q=(E*Ht-F*Hr)/j2; lap=dr(P)+s(dt(Q),0); t=lambda x:s(s(x,0),0)
        return ((lap+t(j*2*He*(He**2-Ke)))*t(v)).sum()*h*2*np.pi/M/np.pi
    e=1e-3; B=(8*(grad(e)-grad(-e))-(grad(2*e)-grad(-2*e)))/12/e
    print(f"h {h} M {M}: W0/pi {W0:.8f} intK/pi {kk:.8f} conformal error {conf:.1e} first order/pi {e1:+.1e} | (A) s^2 coefficient/pi {A:.8f} | (B) |s t| coefficient/pi {B:.6f} orientation {orient} sup|n.N| ok",flush=True)
for h,M,L in ((.02,512,4.5),(.02,512,5.5),(.0125,768,5.5),(.01,1024,4.5),(.01,1024,5.5)): run(h,M,L)
