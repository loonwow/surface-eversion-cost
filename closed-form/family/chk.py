import numpy as np
x,w=np.polynomial.legendre.leggauss(120); rho=((x+1)/2)[:,None]; wr=w/2
th=(np.arange(720)+.5)*2*np.pi/720
for p in (2,3,4,5):
    s=(2*p-1)**.5; r=2*s/(p-1); k=(p-1)/p
    z=np.sqrt(rho)*np.exp(1j*th)[None,:]; D=z**(2*p)+r*z**p-1
    # metric check
    P=[1j*(z**(2*p-1)-z),(z**(2*p-1)+z),1j*k*(z**(2*p)+1)]
    dP=[1j*((2*p-1)*z**(2*p-2)-1),(2*p-1)*z**(2*p-2)+1,2j*p*k*z**(2*p-1)]
    dD=2*p*z**(2*p-1)+r*p*z**(p-1)
    dF=[(a*D-b*dD)/D**2 for a,b in zip(dP,P)]
    lam2=sum(abs(a)**2 for a in dF)/2
    M=rho**(2*p-1)+s*s*(rho**p+rho**(p-1))+1+2*s*rho**(p/2)*(1-rho**(p-1))*np.cos(p*th)
    q=lam2*abs(D)**4/M**2
    X=[(a/D).real for a in P]
    res=[]
    A=32*s**4*(p-1)**4*rho**(2*p-4)*abs(D)**8/M**6; B=32*s*s*(p-1)**2*rho**(p-2)*abs(D)**2/M**2
    r0=sum(a*a for a in X)
    a0=(wr*(A*r0**2+B*r0).mean(1)).sum(); a2=(wr*(A*(2*r0+4*X[2]**2)+B).mean(1)).sum(); a4=(wr*A.mean(1)).sum()
    r0b=(rho**(2*p-1)+rho)/abs(D)**2+2*(z**(2*p)/D**2).real+(-k*((z**(2*p)+1)/D).imag)**2
    print(p,"metric const",q.min(),q.max(),"r0 ok",abs(r0-r0b).max(),"a0 a2 a4",a0,a2,a4,"C(k)",a0+a2*k*k+a4*k**4,"C(.5)",a0+a2/4+a4/16)
