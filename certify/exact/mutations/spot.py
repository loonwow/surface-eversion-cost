# Independent of cert, assemble, ref_numeric: W from SPEC.md. Uses the (theta,phi) sphere parametrisation, complex numpy in polynomials,
# derivatives by truncated Taylor in (eps1,eps2) written from scratch; also complex s.  Trapezoid in phi, Gauss in Z=cos(theta).
import numpy as np
co=[tuple(map(int,l.split())) for l in open('/tmp/x/coeffs.txt') if l.strip()]
R3=np.sqrt(np.longdouble(3))
IDX=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
def mul(a,b):
    o=[0]*6
    for i,p in enumerate(IDX):
        for j,q in enumerate(IDX):
            r=(p[0]+q[0],p[1]+q[1])
            if r in IDX: o[IDX.index(r)]=o[IDX.index(r)]+a[i]*b[j]
    return o
def add(*L): return [sum(x) for x in zip(*L)]
def sc(a,k): return [x*k for x in a]
def inv(a):
    i0=1/a[0]; t=[0*a[0]]+[-x*i0 for x in a[1:]]; t2=mul(t,t); r=[i0*(x+y) for x,y in zip(t,t2)]; r[0]=i0; return r
def conj(a): return [np.conj(x) for x in a]
def real(a): return [np.real(x) for x in a]
def pieces(nz,nphi):
    LD=np.longdouble
    x,w=np.polynomial.legendre.leggauss(nz)
    x=x.astype(LD); w=w.astype(LD)
    # polish the nodes in long double
    for _ in range(2):
        p0=np.ones_like(x);p1=x.copy()
        for k in range(2,nz+1): p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/k
        dp=nz*(x*p1-p0)/(x*x-1); x=x-p1/dp
    p0=np.ones_like(x);p1=x.copy()
    for k in range(2,nz+1): p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/k
    dp=nz*(x*p1-p0)/(x*x-1); w=2/((1-x*x)*dp*dp)
    PI=4*np.arctan(LD(1)); th=np.arccos(x); ph=np.arange(nphi)*2*PI/nphi
    TH,PH=np.meshgrid(th,ph,indexing='ij'); o=np.ones_like(TH); z=0*o
    st=[np.sin(TH),np.cos(TH),z,-np.sin(TH)/2,z,z]; ct=[np.cos(TH),-np.sin(TH),z,-np.cos(TH)/2,z,z]
    cp=[np.cos(PH),z,-np.sin(PH),z,z,-np.cos(PH)/2]; sp=[np.sin(PH),z,np.cos(PH),z,z,-np.sin(PH)/2]
    X,Y,Z=mul(st,cp),mul(st,sp),ct
    # homogeneous: Z=(|b|^2-|a|^2)/(..): a=sin(th/2)e^{i phi}, b=cos(th/2)
    h=TH/2; a=mul([np.sin(h),np.cos(h)/2,z,-np.sin(h)/8,z,z],[u+1j*v for u,v in zip(cp,sp)]); b=[np.cos(h)+0j,-np.sin(h)/2,z,-np.cos(h)/8,z,z]
    a2,b2,ab=mul(a,a),mul(b,b),mul(a,b); a4,b4,q=mul(a2,a2),mul(b2,b2),mul(ab,ab)
    D=add(a4,sc(q,2*R3),sc(b4,-1)); Ds=add(a4,sc(q,-2*R3),sc(b4,-1))
    N=[sc(mul(ab,add(a2,sc(b2,-1))),1j),mul(ab,add(a2,b2)),sc(add(a4,b4),.5j)]
    cD=conj(D); DD=real(mul(D,cD)); A=[real(mul(n,cD)) for n in N]
    C=add(sc(add(*[real(mul(n,conj(n))) for n in N]),LD(1)/2),sc(real(mul(Ds,cD)),-LD(1)/8),A[2],sc(DD,LD(1)/4))
    A[2]=add(A[2],sc(DD,LD(1)/2)); iC=inv(C); P=[[mul(t,iC) for t in A]]
    pw=lambda v:[[o,z,z,z,z,z]]+[None]*9
    PW=[]
    for v in(X,Y,Z):
        L=[[o,z,z,z,z,z]]
        for _ in range(9): L.append(mul(L[-1],v))
        PW.append(L)
    for k in(1,2,3):
        S=[[z]*6 for _ in range(3)]
        for (kk,i,j,l,*abc) in co:
            if kk==k:
                m=mul(mul(PW[0][i],PW[1][j]),PW[2][l])
                for d in range(3): S[d]=add(S[d],sc(m,LD(abc[d])/65536))
        P.append(S)
    wt=(w[:,None]/np.sin(TH))*2*PI/nphi   # dZ dphi = sin th dth dphi ; integrand is per dth dphi
    return np.array(P,dtype=LD),wt
def F(P,s):
    p=P[0]+s*P[1]+s*s*P[2]+s**3*P[3]
    x,y,xx,xy,yy=p[:,1],p[:,2],2*p[:,3],p[:,4],2*p[:,5]
    n=np.stack([x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]]); d=lambda u,v:(u*v).sum(0)
    g=d(n,n); M=d(x,x)*d(yy,n)-2*d(x,y)*d(xy,n)+d(y,y)*d(xx,n)
    return M*M/4/g**np.longdouble(2.5), g
def Wv(Pw,s): f,g=F(Pw[0],s); return (f*Pw[1]).sum()
