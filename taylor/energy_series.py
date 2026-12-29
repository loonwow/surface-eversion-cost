"""Independent numerical check: Taylor coefficients in e of the true bending energy W of the pushed halfway shape
Psi + e*(s + t*v0)*N, by quadrature of exact derivatives (power-series arithmetic, no finite differences).
usage: energy_series.py NR NTH"""
import numpy as np, sys
I=1j; s3=3**.5; al=(6**.5-2**.5)/2; ga=(6**.5+2**.5)/2; ORD=4
mon=[(a,b) for a in range(3) for b in range(3-a)]; ix={m:j for j,m in enumerate(mon)}
class J:                      # series in x,y (total degree<=2) and e (degree<=ORD); c[e][mon] -> array or 0
    def __init__(s,c): s.c=c
    def __add__(s,o):
        if not isinstance(o,J): o=K(o)
        n=max(len(s.c),len(o.c)); g=lambda c,k,m:c[k][m] if k<len(c) else 0.
        return J([[g(s.c,k,m)+g(o.c,k,m) for m in range(6)] for k in range(n)])
    __radd__=__add__
    def __neg__(s): return J([[-a for a in r] for r in s.c])
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,J): return J([[a*o for a in r] for r in s.c])
        n=min(ORD+1,len(s.c)+len(o.c)-1); r=[[0.]*6 for _ in range(n)]
        for k,a in enumerate(s.c):
            for l,b in enumerate(o.c):
                if k+l<n:
                    for p,m in enumerate(mon):
                        for q,mm in enumerate(mon):
                            t=(m[0]+mm[0],m[1]+mm[1])
                            if sum(t)<3: r[k+l][ix[t]]=r[k+l][ix[t]]+a[p]*b[q]
        return J(r)
    __rmul__=__mul__
    def fn(s,ders):           # f(s) from derivatives/k! at the base value
        e=J([[0.]+list(s.c[0][1:])]+[list(r) for r in s.c[1:]]); r=K(ders[-1])
        for d in ders[-2::-1]: r=r*e+d
        return r
    def inv(s): b=s.c[0][0]; n=NT(s); return s.fn([(-1)**k/b**(k+1) for k in range(n)])
    def d(s,*w):              # derivative value-series in e at the point: returns J with only constant part
        m=(w.count(0),w.count(1)); f=2. if m in((2,0),(0,2)) else 1.; return J([[f*r[ix[m]]]+[0.]*5 for r in s.c])
def NT(s): return 3 if len(s.c)==1 else ORD+3
def K(v): return J([[v]+[0.]*5])
def pw(s,a):                  # s**a
    b=s.c[0][0]; t=[b**a]
    for k in range(1,NT(s)): t.append(t[-1]*(a-k+1)/(k*b))
    return s.fn(t)
def re(s): return J([[np.real(a) for a in r] for r in s.c])
def _fl(m,b):
    e=J([[0.]+list(m.c[0][1:])]); return e+(-0.5)*(e*e)+np.log(np.abs(b))
J.fn_log=_fl
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a,b): return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
Qc=None
def fields(z,zeta,c0=.5):
    """X, |X|^2, N of halfway shape, u0; zeta = z-al supplied accurately"""
    one=np.ones_like(z.real); Z=J([[z,1j*one,0.,one+0j,0.,0.]]); e=J([[zeta,1j*one,0.,one+0j,0.,0.]])
    z2=Z*Z; D=e*(e+2*al)*(z2+ga*ga); Di=D.inv(); P=[(z2*Z-Z)*I,z2*Z+Z,(z2*z2+1)*(.5*I)]
    F=[p*Di for p in P]; dP=[(3*z2-1)*I,3*z2+1,z2*Z*(2*I)]; dD=4*z2*Z+4*s3*Z
    G=[a*D-p*dD for a,p in zip(dP,P)]; g=G[2]*(G[0]-G[1]*I).inv() ; gg=re(g)*re(g)+re(g*(-I))*re(g*(-I)); m=(gg+1).inv()
    n=[2*re(g)*m,2*re(g*(-I))*m,(gg-1)*m]; X=[re(f) for f in F]
    l1=e.__mul__(1/zeta).fn_log(zeta); l2=((e+2*al)*(1/(zeta+2*al))).fn_log(zeta+2*al)
    c=(Z-I*ga); d=(Z+I*ga); l3=(c*(1/c.c[0][0])).fn_log(c.c[0][0]); l4=(d*(1/d.c[0][0])).fn_log(d.c[0][0])
    R=[qpoly(j,Z)*Di*Di for j in range(3)]
    h=(2/3)**.5; lg=[-h*(re(l1)-re(l2)), h*(re(l3)-re(l4)), (1/s3)*(re(l3)+re(l4)-re(l1)-re(l2)+(-np.log(ga*ga)))]
    Y=[re(r)+l for r,l in zip(R,lg)]; Xc=[X[0],X[1],X[2]+c0]
    return Xc,n,dot(Y,n)+2*n[2],D      # + 2 n3 (a null direction) makes u0 fully symmetric
def setQ():
    import io,contextlib
    with contextlib.redirect_stdout(io.StringIO()): import ends
    val=lambda c:float(c.v[0])+float(c.v[1])*s3+1j*(float(c.v[2])+float(c.v[3])*s3)
    global QN; QN=[[val(c) for c in q] for q in ends.Q]
def qpoly(j,Z):
    r=K(0.)
    for c in reversed(QN[j]): r=r*Z+c
    return r
def density(z,zeta,s,t,c0=.5):
    X,n,u0,D=fields(z,zeta,c0); r2=dot(X,X); ir=r2.inv(); h=dot(X,n)
    Psi=[x*ir for x in X]; N=[a-2*h*x*ir for a,x in zip(n,X)]; v=s+t*(u0*ir)
    E1=J([[0.]*6,[1.]+[0.]*5]); f=[p+E1*(v*q) for p,q in zip(Psi,N)]
    fx=[a.d(0) for a in f]; fy=[a.d(1) for a in f]; M=cross(fx,fy); E=dot(fx,fx);Fm=dot(fx,fy);Gm=dot(fy,fy); J2=dot(M,M)
    num=dot([a.d(0,0) for a in f],M)*Gm-2*dot([a.d(0,1) for a in f],M)*Fm+dot([a.d(1,1) for a in f],M)*E
    r=num*num*pw(J2,-2.5)*.25; out=[np.broadcast_to(x[0],z.shape) for x in r.c]
    K_=[a.d(0) for a in n],[a.d(1) for a in n]; dn2=(dot(K_[0],K_[0])+dot(K_[1],K_[1])).c[0][0]    # = -2K lam2
    Xx=[a.d(0) for a in X]; lam2=dot(Xx,Xx).c[0][0]; q=dn2*r2.c[0][0]
    return out+[q*q/(2*lam2)+4*q, r2.c[0][0]]                    # integrand 2K^2|X|^4 - 8K|X|^2
def quad(nr,nth,s,t):
    """unit disc = 2 x right half disc (z->-z); outside = image of the inside with e -> -e (4-fold symmetry)"""
    tot=0; mn=9e9; x,w=np.polynomial.legendre.leggauss(nth); rr,wr=np.polynomial.legendre.leggauss(nr); rr=(rr+1)/2; wr=wr/2
    a=np.arctan2(1,-al)                                                # direction from the end to the corner z=i
    for lo,hi,flat in ((0,a,False),(a,np.pi,True),(-a,0,False),(-np.pi,-a,True)):
        th=(lo+hi)/2+(hi-lo)/2*x; wt=w*(hi-lo)/2
        R=-al/np.cos(th) if flat else -al*np.cos(th)+np.sqrt(1-(al*np.sin(th))**2)
        r=R[:,None]*rr[None,:]**2; W=wt[:,None]*wr[None,:]*2*rr[None,:]*R[:,None]*r
        ze=r*np.exp(1j*th)[:,None]; d=density(al+ze,ze,s,t); mn=min(mn,d[-1].min())
        tot=tot+2*np.array([(W*y).sum() for y in d[:-1]])              # 2: z -> -z
    return tot,mn
if __name__=="__main__":
    setQ(); nr,nth=int(sys.argv[1]),int(sys.argv[2])
    rng=np.random.default_rng(1); z=rng.normal(size=5)*.5+1j*rng.normal(size=5)*.5; zz=1j/np.conj(z)
    a=fields(z,z-al)[2].c[0][0]; b=fields(zz,zz-al)[2].c[0][0]; na=fields(z,z-al)[1]
    print("u0 symmetry, u0(sigma z)-u0(z):",(b-a).round(12)," u0(-z)-u0(z):",(fields(-z,-z-al)[2].c[0][0]-a).round(12)," u0(conj)-u0:",(fields(z.conj(),z.conj()-al)[2].c[0][0]-a).round(12)," n3",na[2].c[0][0].round(3))
    for s,t in((1,0),(0,1),(1,1),(1,-1)):
        T,mn=quad(nr,nth,s,t); T=2*T                                   # outside half: even orders equal, odd cancel
        print(f"push s={s} t={t:+d}: W0/pi {T[0]/np.pi:.9f}  inner-disc e^1 {T[1]/2:+.3e}  e^2 coeff/pi {T[2]/np.pi:+.8f}  e^4 coeff/pi {T[4]/np.pi:+.6f}  c/2pi {T[5]/2/np.pi:.8f}  min|X|^2 {mn:.4f}",flush=True)
