import numpy as np
s3=3**.5
x,w=np.polynomial.legendre.leggauss(80); r=(x+1)/2; wr=w/2
th=(np.arange(200)+.5)*2*np.pi/200
rho=r[:,None]; z=np.sqrt(rho)*np.exp(1j*th)[None,:]
D=z**4+2*s3*z**2-1
F=[1j*(z**3-z)/D,(z**3+z)/D,.5j*(z**4+1)/D]
X=[f.real for f in F]; X[2]=X[2]+.5
S=sum(a*a for a in X)*abs(D)**2
M=(1+rho)**3+2*s3*rho*(1-rho)*np.cos(2*th)
I=288*S**2*abs(D)**4/M**6+96*S/M**2
print((wr*I.mean(1)).sum())
