# independent: own formulas, spherical (theta,phi) grids via z charts, autodiff by mpmath-free truncated jets in numpy
import numpy as np, sys
s3=np.sqrt(3)
co=[list(map(int,l.split())) for l in open('/mnt/project-files/eversion-paper/certify/exact/coeffs.txt') if l.strip()]
class J: # 2-var second order jets, complex allowed
    def __init__(s,*v): s.v=v
    def __add__(a,b):
        if not isinstance(b,J): return J(a.v[0]+b,*a.v[1:])
        return J(*[x+y for x,y in zip(a.v,b.v)])
    __radd__=__add__
    def __neg__(a): return J(*[-x for x in a.v])
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,J): return J(*[x*b for x in a.v])
        p,q=a.v,b.v
        return J(p[0]*q[0],p[1]*q[0]+p[0]*q[1],p[2]*q[0]+p[0]*q[2],p[3]*q[0]+2*p[1]*q[1]+p[0]*q[3],p[4]*q[0]+p[1]*q[2]+p[2]*q[1]+p[0]*q[4],p[5]*q[0]+2*p[2]*q[2]+p[0]*q[5])
    __rmul__=__mul__
    def inv(a):
        p=a.v; i=1/p[0]
        return J(i,-p[1]*i**2,-p[2]*i**2,2*p[1]**2*i**3-p[3]*i**2,2*p[1]*p[2]*i**3-p[4]*i**2,2*p[2]**2*i**3-p[5]*i**2)
    def cj(a): return J(*[np.conj(x) for x in a.v])
    def re(a): return J(*[np.real(x) for x in a.v])
    def im(a): return J(*[np.imag(x) for x in a.v])
def surf(z,w): # z=a/b hom coords jets; returns Psi and C1..3 as jets
    a,b=z,w
    a2,b2=a*a,b*b;a4,b4=a2*a2,b2*b2;ab=a*b
    D=a4+2*s3*(a2*b2)-b4;Ds=a4-2*s3*(a2*b2)-b4
    N=[1j*(ab*(a2-b2)),ab*(a2+b2),0.5j*(a4+b4)]
    Dc=D.cj(); DD=(D*Dc).re()
    A=[(n*Dc).re() for n in N]; N3=A[2]; A[2]=A[2]+0.5*DD
    C=0.5*sum(((n*n.cj()).re() for n in N[1:]),(N[0]*N[0].cj()).re())-0.125*(Ds*Dc).re()+N3+0.25*DD
    ic=C.inv(); Q=[[x*ic for x in A]]
    r=((a*a.cj()).re()+(b*b.cj()).re()).inv(); h=a*b.cj()
    p=[2*h.re()*r,2*h.im()*r,((b*b.cj()).re()-(a*a.cj()).re())*r]
    one=J(*[np.ones_like(p[0].v[0])]+[np.zeros_like(p[0].v[0])]*5)
    for k in (1,2,3):
        S=[0*one,0*one,0*one]
        for kk,i,j,l,*c in co:
            if kk!=k: continue
            m=one
            for q,e in zip(p,(i,j,l)):
                for _ in range(e): m=m*q
            for t in range(3):
                if c[t]: S[t]=S[t]+(c[t]/65536)*m
        Q.append(S)
    return Q
n=int(sys.argv[1]) if len(sys.argv)>1 else 160
x,wx=np.polynomial.legendre.leggauss(n)
r=(x+1)/2; ph=np.arange(2*n)*np.pi/n
R,PH=np.meshgrid(r,ph,indexing='ij'); Wt=(wx/2)[:,None]*np.pi/n
zz=0*R
e=np.exp(1j*PH); Z=J(R*e,e,1j*R*e,zz,1j*e,-R*e); O=J(1+0j*R,*[0j*R]*5)
ch=[surf(Z,O),surf(O,Z)]
def dens(P):
    X=np.array([[P[c].v[i] for c in range(3)] for i in range(6)])
    nn=np.cross(X[1],X[2],axis=0);dt=lambda a,b:(a*b).sum(0)
    E,F,G=dt(X[1],X[1]),dt(X[1],X[2]),dt(X[2],X[2]);g=dt(nn,nn)
    M=E*dt(X[5],nn)-2*F*dt(X[4],nn)+G*dt(X[3],nn)
    Lk=dt(X[3],nn)*dt(X[5],nn)-dt(X[4],nn)**2
    return M*M/(4*g**2.5),g,Lk/g**1.5
def W(s,extra=None):
    t=0;mg=9e9;K=0
    for q in ch:
        P=[q[0][c]+s*q[1][c]+s*s*q[2][c]+s**3*q[3][c] for c in range(3)]
        d,g,k=dens(P); t+=(d*Wt).sum();K+=(k*Wt).sum(); mg=min(mg,(np.sqrt(g)/R*(1+R*R)**2/4).min())
    return t/np.pi,mg,K/np.pi
if __name__=='__main__':
    for s in (0,1e-3,.0202,.05,.1,.3,.5,1): print(s,*W(s))
    h=1e-3; print('W1(0),W2(0)/2',(W(h)[0]-W(-h)[0])/2/h,(W(h)[0]+W(-h)[0]-2*W(0)[0])/2/h/h)
    v=[W(s)[0] for s in np.linspace(0,1,201)]; d=np.diff(v); print('max step',d.max(),d.argmax(), 'min area ratio',min(W(s)[1] for s in np.linspace(0,1,101)))
    # criticality in random polynomial directions
    rng=np.random.default_rng(1)
    for T in range(4):
        c=rng.normal(size=(3,3,3)); 
        def f(t):
            tot=0
            for q,(a,b) in zip(ch,((Z,O),(O,Z))):
                rr=((a*a.cj()).re()+(b*b.cj()).re()).inv();hh=a*b.cj();p=[2*hh.re()*rr,2*hh.im()*rr,((b*b.cj()).re()-(a*a.cj()).re())*rr]
                P=[]
                for k in range(3):
                    m=q[0][k]
                    for i in range(3):
                        m=m+t*c[k,i,0]*p[i]
                        for j in range(3): m=m+t*c[k,i,j]*0.3*(p[i]*p[j])
                    P.append(m)
                tot+=(dens(P)[0]*Wt).sum()
            return tot/np.pi
        h=1e-4; print('first variation, random dir',(f(h)-f(-h))/2/h,'second',(f(h)+f(-h)-2*f(0))/h/h)
