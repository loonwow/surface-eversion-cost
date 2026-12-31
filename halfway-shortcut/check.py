import numpy as np
from numpy.polynomial import polynomial as P
def mul(a,b):
    r=np.zeros((a.shape[0]+b.shape[0]-1,a.shape[1]+b.shape[1]-1),complex)
    for i in range(a.shape[0]):
        for j in range(a.shape[1]):
            if a[i,j]: r[i:i+b.shape[0],j:j+b.shape[1]]+=a[i,j]*b
    return r
def ad(*t):
    n=max(max(x.shape) for _,x in t); r=np.zeros((n,n),complex)
    for k,x in t: r[:x.shape[0],:x.shape[1]]+=k*x
    return r
q=3**.5
Z=np.zeros((2,2),complex);Z[1,0]=1;Z[0,1]=1j;one=np.ones((1,1),complex)
def pw(n):
    r=one
    for _ in range(n): r=mul(r,Z)
    return r
D=ad((1,pw(4)),(2*q,pw(2)),(-1,one));Ds=ad((1,pw(4)),(-2*q,pw(2)),(-1,one))
N=[ad((1j,pw(3)),(-1j,pw(1))),ad((1,pw(3)),(1,pw(1))),ad((.5j,pw(4)),(.5j,one))]
for h in (3/16,.5):
    b=lambda f:np.conj(f)
    re=lambda f:np.real(f)+0j
    DD=mul(D,b(D)); A=[re(mul(n,b(D))) for n in N]; A[2]=ad((1,A[2]),(h,DD))
    C=ad((.5,ad(*[(1,mul(n,b(n))) for n in N])),(-1/8,re(mul(Ds,b(D)))),(2*h,re(mul(N[2],b(D)))),(h*h,DD))
    d=ad(*([(1,mul(a,a)) for a in A]+[(-1,mul(C,DD))])); print('A.A=C|D|^2 residue',abs(d).max())
    print('degree-8 part /|z|^8:',[round(sum(C[i,8-i].real*np.cos(t)**i*np.sin(t)**(8-i) for i in range(9)),6) for t in (0,.4,1,2)])
    dx=lambda a:P.polyder(a,axis=0) ; dy=lambda a:P.polyder(a,axis=1)
    ev=lambda a,x,y:P.polyval2d(x,y,a).real
    def lap(x,y): return (ev(C,x,y)*(ev(dx(dx(C)),x,y)+ev(dy(dy(C)),x,y))-ev(dx(C),x,y)**2-ev(dy(C),x,y)**2)/ev(C,x,y)**2
    def dens(x,y):
        c=[ev(f(C),x,y) for f in (lambda a:a,dx,dy,lambda a:dx(dx(a)),lambda a:dx(dy(a)),lambda a:dy(dy(a)))]
        r=[]
        for a in A:
            a=[ev(f(a),x,y) for f in (lambda a:a,dx,dy,lambda a:dx(dx(a)),lambda a:dx(dy(a)),lambda a:dy(dy(a)))]
            p=a[0]/c[0];px=(a[1]-p*c[1])/c[0];py=(a[2]-p*c[2])/c[0]
            r.append([px,py,(a[3]-2*px*c[1]-p*c[3])/c[0],(a[4]-px*c[2]-py*c[1]-p*c[4])/c[0],(a[5]-2*py*c[2]-p*c[5])/c[0]])
        X,Y,u,v,w=np.array(r).T;n=np.cross(X,Y);g=n@n
        return ((X@X)*(w@n)-2*(X@Y)*(v@n)+(Y@Y)*(u@n))**2/4/g**2.5
    for p in [(.3,.7),(-1.1,.2),(.51,.01),(2,-1.3)]: print(p,dens(*p),lap(*p))
    t,wt=np.polynomial.legendre.leggauss(160);ph=np.arange(320)*2*np.pi/320;T,F=np.meshgrid(t,ph);R=np.sqrt((1-T)/(1+T));x,y=R*np.cos(F),R*np.sin(F)
    print('W/pi',((lap(x,y)*(1+R*R)**2/4)*wt).sum()*2/320)
