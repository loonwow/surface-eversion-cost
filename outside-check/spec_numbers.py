"""The new Spec.lean (certify/exact/lean-kernel/src) typed over line by line into floating point (six faces, homogeneous coordinates a, b), and compared with numerics.py."""
import numpy as np
from surface import Jet, mg, dot, cross
import numerics as nu
n=60; t,w=np.polynomial.legendre.leggauss(n); U,V=np.meshgrid(t,t,indexing='ij'); WT=np.outer(w,w); O=np.ones_like(U); Z=0*O
u=Jet([U,O,Z,Z,Z,Z]); v=Jet([V,Z,O,Z,Z,Z]); one=Jet([O,Z,Z,Z,Z,Z]); zero=Jet([Z]*6); r3=np.sqrt(3)
mul=lambda a,b:(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cadd(*x): return (sum((p[0] for p in x[1:]),x[0][0]),sum((p[1] for p in x[1:]),x[0][1]))
sc=lambda c,a:(c*a[0],c*a[1]); I=(zero,one); rc=lambda a,b:a[0]*b[0]+a[1]*b[1]
def Path(uu,vv,a,b):
    a2=mul(a,a);b2=mul(b,b);a4=mul(a2,a2);b4=mul(b2,b2);ab2=mul(a2,b2)
    D=cadd(a4,sc(2*r3,ab2),sc(-1.,b4)); Ds=cadd(a4,sc(-2*r3,ab2),sc(-1.,b4))
    a3b=mul(mul(a2,a),b); ab3=mul(a,mul(b2,b))
    N=[mul(I,cadd(a3b,sc(-1.,ab3))),cadd(a3b,ab3),mul(I,sc(.5,cadd(a4,b4)))]
    A=[rc(N[0],D),rc(N[1],D),rc(N[2],D)+3/16*rc(D,D)]
    C=.5*(rc(N[0],N[0])+rc(N[1],N[1])+rc(N[2],N[2]))-1/8*rc(Ds,D)+3/8*rc(N[2],D)+9/256*rc(D,D)
    i=(rc(a,a)+rc(b,b)).inv(); p=[2.*rc(a,b)*i,2.*(a[1]*b[0]-a[0]*b[1])*i,(rc(b,b)-rc(a,a))*i]; r2=p[0]*p[0]+p[1]*p[1]
    U1=[(7-5.*r2)*p[0]+(1/3)*(p[0]*p[0]*p[0]-3.*p[0]*p[1]*p[1]), (-(7-5.*r2))*p[1]+(1/3)*(3.*p[0]*p[0]*p[1]-p[1]*p[1]*p[1]),4.*p[2]-(4/3)*(p[0]*p[1])]
    U2=[-3.*p[1]*p[2],-3.*p[0]*p[2],-5.*r2]; U3=[p[1],p[0],-p[2]]; iC=C.inv()
    return [uu**3*(A[c]*iC)+uu**2*vv*U1[c]+uu*vv**2*U2[c]+vv**3*U3[c] for c in range(3)],p
def faces():
    q=1+u+.25*((1-u)*(1+v*v)); m=(one,-v)
    return [((.5*u,.5*v),(one,zero)),((one,zero),(.5*u,.5*v)),((q,zero),m),((zero,q),m),((-q,zero),m),((zero,-q),m)]
def energy(uu,vv):
    e=0;gm=9e9
    for a,b in faces():
        P,p=Path(uu,vv,a,b); m,g=mg([[P[c].c[j] for c in range(3)] for j in range(6)]); e+=(WT*m*m*g**-2.5/4).sum(); gm=min(gm,g.min())
    return e/np.pi,gm
x,y,Wt=nu.disc(60,200); S=nu.pieces(x,y,nu.k,np.ones_like(x))
for uv in ((1,0),(1,.12),(1,-.5),(1,1),(.5,1),(.2,-1),(0,1),(0,-1)):
    a,b=nu.D(S,Wt,*uv),nu.D(S,Wt,uv[0],-uv[1]); print(uv,"Spec %.9f  own %.9f  min g on faces %.3g"%(energy(*uv)[0],a[0]+b[0],energy(*uv)[1]))
# ends: the sphere is the same, the side is exchanged (sign of normal . position, same parameters)
for s in (1,-1):
    sg=[]
    for a,b in faces():
        P,p=Path(0,s,a,b); nn=cross([P[c].c[1] for c in range(3)],[P[c].c[2] for c in range(3)]); sg.append(np.sign(sum(nn[c]*P[c].c[0] for c in range(3))))
        assert np.allclose(sum(P[c].c[0]**2 for c in range(3)),1)
    print("end v=%d: round unit sphere; sign of normal.position per face:"%s,[set(q.ravel().tolist()) for q in sg])
