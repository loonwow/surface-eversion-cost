# plain floating-point check: defining formula, spectral theta-derivative, FFT in theta / 8th-order differences in rho, trapezoid rule
import numpy as np,sys
def load(fn):
    d={}
    for l in open(fn):
        a=l.split(); d.setdefault(int(a[0]),{})[tuple(map(int,a[1:4]))]=[float.fromhex(v) if 'x' in v else float(v) for v in a[4:]]
    return d
def W(co,psi=1,h=.0125,M=1024,L=9.):
    r=np.arange(-L-4*h,L+4.5*h,h)+.00137; th=2*np.pi*(np.arange(M)+.3)/M; R,T=np.meshgrid(r,th,indexing='ij')
    w=np.exp(R+1j*T); x,y,z=np.cos(T)/np.cosh(R),np.sin(T)/np.cosh(R),-np.tanh(R); f=np.zeros((3,)+R.shape)
    if psi:
        D=w**4+2*np.sqrt(3)*w**2-1; X=np.array([(1j*(w**3-w)/D).real,((w**3+w)/D).real,(.5j*(w**4+1)/D).real+.5]); f+=X/(X**2).sum(0)
    for (i,j,k),c in co.items():
        if any(c): f+=np.multiply.outer(np.array(c),x**i*y**j*z**k)
    c1=[4/5,-1/5,4/105,-1/280]; c2=[8/5,-1/5,8/315,-1/560]; n=len(r)
    s=lambda g,k:g[:,4+k:n-4+k]
    dr=lambda g:sum(c*(s(g,k+1)-s(g,-k-1)) for k,c in enumerate(c1))/h
    drr=lambda g:(-205/72*s(g,0)+sum(c*(s(g,k+1)+s(g,-k-1)) for k,c in enumerate(c2)))/h**2
    K=np.fft.fftfreq(M,1/M)
    dt=lambda g,p:np.fft.ifft(np.fft.fft(g,axis=2)*(1j*K)**p,axis=2).real
    ft=dt(f,1); a,b,rr,rt,tt=dr(f),s(ft,0),drr(f),dr(ft),s(dt(f,2),0)
    dot=lambda p,q:(p*q).sum(0); nn=np.cross(a,b,axis=0); EE,F,G=dot(a,a),dot(a,b),dot(b,b); g=dot(nn,nn)
    m=EE*dot(tt,nn)-2*F*dot(rt,nn)+G*dot(rr,nn); return (m*m/(4*g**2.5)).sum()*h*2*np.pi/M/np.pi
d=load('nodes.txt'); mix=lambda a,b,t:{k:[(1-t)*p+t*q for p,q in zip(a[k],b[k])] for k in a}
for leg,t in [(0,0),(0,.5),(1,0),(1,.5),(2,0),(2,.5),(3,0),(3,.5),(3,1)]: print('float W/pi leg',leg,'t',t,'%.7f'%W(mix(d[leg],d[leg+1],t)),flush=True)
e=load('t_ell.txt'); print('float ellipsoid 1,1.5,2: %.7f'%W(e[0],0)); print('float sphere %.7f'%W(load('t_sphere.txt')[0],0))
