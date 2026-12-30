import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
# ordinary numerics for the one formula F_s, from SPEC.md only (automatic differentiation in x,y). NOT rigorous.
import numpy as np, sys
L=[list(map(int,l.split())) for l in open('coeffs.txt')]
class J: # second-order jet: v,x,y,xx,xy,yy
    def __init__(s,*c): s.c=c
    def __add__(a,b): b=b if isinstance(b,J) else con(b); return J(*[p+q for p,q in zip(a.c,b.c)])
    __radd__=__add__
    def __neg__(a): return J(*[-p for p in a.c])
    def __sub__(a,b): return a+(-b)
    def __mul__(a,b):
        if not isinstance(b,J): return J(*[p*b for p in a.c])
        v,x,y,xx,xy,yy=a.c;V,X,Y,XX,XY,YY=b.c
        return J(v*V,x*V+v*X,y*V+v*Y,xx*V+2*x*X+v*XX,xy*V+x*Y+y*X+v*XY,yy*V+2*y*Y+v*YY)
    __rmul__=__mul__
    def inv(a):
        v,x,y,xx,xy,yy=a.c;i=1/v
        return J(i,-x*i*i,-y*i*i,2*x*x*i**3-xx*i*i,2*x*y*i**3-xy*i*i,2*y*y*i**3-yy*i*i)
def con(b): return J(b,0,0,0,0,0)
r3=3**.5
def cm(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def ca(a,b,s=1.): return (a[0]+b[0]*s,a[1]+b[1]*s)
def cs(a,s): return (a[0]*s,a[1]*s)
def ci(a): return (-a[1],a[0])
def surf(X,Y,s,inv):
    z=(X,Y); one=(con(1.),con(0.)); p=[one]
    for _ in range(4): p.append(cm(p[-1],z))
    if inv: # z -> 1/z, everything multiplied by z^4
        p=p[::-1]
    D=ca(ca(p[4],p[2],2*r3),p[0],-1);Ds=ca(ca(p[4],p[2],-2*r3),p[0],-1)
    N=[ci(ca(p[3],p[1],-1)),ca(p[3],p[1]),cs(ci(ca(p[4],p[0])),.5)]
    re=lambda a,b:a[0]*b[0]+a[1]*b[1]
    DD=re(D,D);A=[re(n,D) for n in N];A[2]=A[2]+DD*.5
    C=(re(N[0],N[0])+re(N[1],N[1])+re(N[2],N[2]))*.5-re(Ds,D)*.125+re(N[2],D)+DD*.25
    iC=C.inv();o=[a*iC*(1-s*s) for a in A]
    q=(con(1.)+X*X+Y*Y).inv();P=[2*(X*q),2*(Y*q)*(-1 if inv else 1),(con(1.)-X*X-Y*Y)*q*(-1 if inv else 1)]
    for k,i,j,l,a,b,c in L:
        t=con((s**5 if k==4 else (1-s*s)*(1.5*s)**k)/65536)
        for f,e in zip(P,(i,j,l)):
            for _ in range(e): t=t*f
        for d,u in enumerate((a,b,c)): 
            if u: o[d]=o[d]+t*float(u)
    return o
def W(s,nr=200,m=256):
    g,w=np.polynomial.legendre.leggauss(nr);r=(g+1)/2;th=np.arange(m)*2*np.pi/m;tot=0;mg=9e9
    R,T=np.meshgrid(r,th,indexing='ij');x,y=R*np.cos(T),R*np.sin(T);z=0*x
    for inv in (0,1):
        o=surf(J(x,z+1,z,z,z,z),J(y,z,z+1,z,z,z),s,inv)
        d=[np.array([c.c[i]+z for c in o]) for i in range(6)];_,fx,fy,fxx,fxy,fyy=d
        E,F,G=(fx*fx).sum(0),(fx*fy).sum(0),(fy*fy).sum(0);n=np.cross(fx,fy,axis=0);g2=(n*n).sum(0)
        M=G*(fxx*n).sum(0)-2*F*(fxy*n).sum(0)+E*(fyy*n).sum(0)
        tot+=(M*M/4/g2**2.5*R*w[:,None]/2).sum()*2*np.pi/m;mg=min(mg,g2.min())
    return tot/np.pi,mg
if __name__=='__main__':
    for s in map(float,sys.argv[1:] or ['0','.5','1']): print(s,*W(s))
