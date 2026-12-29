import numpy as np
P=[np.array([1j,0,-1j,0]),np.array([1,0,1,0]),np.array([.5j,0,0,0,.5j])]; D=np.array([1,0,2*3**.5,0,-1]); pv=np.polyval
r,wr=np.polynomial.legendre.leggauss(400); r=(r+1)/2; wr=wr/2; M=1600; t=2*np.pi*(np.arange(M)+.5)/M; z=r[:,None].astype(np.longdouble)*np.exp(1j*t)
d1=[];d2=[];X=[]
for p in P:
    a=np.polysub(np.polymul(np.polyder(p),D),np.polymul(p,np.polyder(D))); b=np.polysub(np.polymul(np.polyder(a),D),2*np.polymul(a,np.polyder(D))); d1.append(pv(a,z)/pv(D,z)**2); d2.append(pv(b,z)/pv(D,z)**3); X.append((pv(p,z)/pv(D,z)).real)
d1,d2,X=map(np.array,(d1,d2,X)); X[2]+=.5; s=(abs(d1)**2).sum(0); k=2*(s*(abs(d2)**2).sum(0)-abs((d2*d1.conj()).sum(0))**2)/s**2; l=s/2; R=(X**2).sum(0)
g=(2*k*k*R*R/l+8*k*R); print(2*(g*(wr*r)[:,None]).sum()*2*np.pi/M/2/np.pi, "intK/pi",-2*(k*(wr*r)[:,None]).sum()*2*np.pi/M/np.pi)
