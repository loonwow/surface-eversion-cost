"""Taylor coefficients in (u,v) up to total degree K, for plain numbers or balls."""
import numpy as np
from ball import B, b
import geom
class Jet:
    def __init__(s,c,K): s.c=c; s.K=K
    def mk(s,o):
        if isinstance(o,Jet): return o
        return Jet({(0,0):o},s.K)
    def __add__(s,o):
        o=s.mk(o); r=dict(s.c)
        for k,x in o.c.items(): r[k]=r[k]+x if k in r else x
        return Jet(r,s.K)
    __radd__=__add__
    def __neg__(s): return s*(-1.)
    def __sub__(s,o): return s+(s.mk(o)*(-1.))
    def __rsub__(s,o): return s*(-1.)+o
    def __mul__(s,o):
        if not isinstance(o,Jet): return Jet({k:x*o for k,x in s.c.items()},s.K)
        r={}
        for (a,c),x in s.c.items():
            for (d,e),y in o.c.items():
                if a+c+d+e<=s.K:
                    k=(a+d,c+e); t=x*y; r[k]=r[k]+t if k in r else t
        return Jet(r,s.K)
    __rmul__=__mul__
    def inv(s):
        c=s.c[0,0]; i=c.inv() if isinstance(c,B) else 1/c; r={(0,0):i}
        for t in range(1,s.K+1):
            for a in range(t+1):
                k=(a,t-a); q=0
                for m,x in s.c.items():
                    if m!=(0,0) and (k[0]-m[0],k[1]-m[1]) in r: q=x*r[k[0]-m[0],k[1]-m[1]]+q
                if not isinstance(q,int): r[k]=q*i*(-1.)
        return Jet(r,s.K)
    def sqrt(s):
        c=s.c[0,0]; q0=c.sqrt() if isinstance(c,B) else np.sqrt(c); r={(0,0):q0}; h=(q0*2.); h=h.inv() if isinstance(h,B) else 1/h
        for t in range(1,s.K+1):
            for a in range(t+1):
                k=(a,t-a); q=s.c.get(k,0*q0)
                for m in list(r):
                    n=(k[0]-m[0],k[1]-m[1])
                    if m!=(0,0) and n!=(0,0) and n in r and n!=k: q=q+r[m]*r[n]*(-1.)
                r[k]=q*h
        return Jet(r,s.K)
def basis(face,u,v,K,s3,raw=False):
    """u,v numbers or balls. returns Psi jets [3], monomial jets [36], 1/rho jet"""
    one=u*0+1.; U_=Jet({(0,0):u,(1,0):one},K); V=Jet({(0,0):v,(0,1):one},K); q=[t if isinstance(t,Jet) else Jet({(0,0):one*t},K) for t in geom.chart(face,U_,V)]
    q=[Jet({k:x for k,x in t.c.items()},K) for t in q]; rho=(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]).sqrt(); ir=rho.inv(); p=[t*ir for t in q]
    A,C=geom.psi_num_den(face,q,rho,s3); psi=None
    if not raw: Ci=C.inv(); psi=[a*Ci for a in A]
    pw=lambda x:[Jet({(0,0):one},K)]+[None]*5
    X,Y=pw(0),pw(0)
    for k in range(1,6): X[k]=X[k-1]*p[0]; Y[k]=Y[k-1]*p[1]
    M=[]
    for i,j,k in geom.MON: t=X[i]*Y[j]; M.append(t*p[2] if k else t)
    return ((A,C) if raw else psi),M,ir
ORD2=[(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
def basis_float(face,u,v):
    psi,M,ir=basis(face,u,v,2,geom.S3); g=lambda j,k:np.real(j.c.get(k,0*u))
    return np.array([[g(p,k) for p in psi] for k in ORD2]),np.array([np.stack([g(m,k) for m in M],1) for k in ORD2]),np.real(ir.c[0,0])**3
