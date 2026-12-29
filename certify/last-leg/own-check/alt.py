# different formula: W = (1/4)∫|dn|^2 dA + 2pi (Gauss-Bonnet), all derivatives by finite differences, Psi = X/|X|^2 straight from Re(N/D)
import numpy as np
s3=3**.5; co=[list(map(int,l.split())) for l in open('/mnt/project-files/eversion-paper/certify/exact/coeffs.txt') if l.strip()]
def P(z,s,inf):
    # inf: z is really w=1/z
    if inf: D=1+2*s3*z**2-z**4; N=[1j*(z-z**3),z+z**3,.5j*(1+z**4)]; p=[2*z.real,-2*z.imag,abs(z)**2-1]
    else: D=z**4+2*s3*z**2-1; N=[1j*(z**3-z),z**3+z,.5j*(z**4+1)]; p=[2*z.real,2*z.imag,1-abs(z)**2]
    p=[q/(1+abs(z)**2) for q in p]
    X=np.array([(n/D).real for n in N]); X[2]+=.5; Y=X/(X*X).sum(0)
    for k,i,j,l,*c in co:
        m=p[0]**i*p[1]**j*p[2]**l*s**k
        for t in range(3): Y[t]+=c[t]/65536*m
    return Y
def d(f,z,h,dirn): return (8*(f(z+h*dirn)-f(z-h*dirn))-(f(z+2*h*dirn)-f(z-2*h*dirn)))/(12*h)
def nrm(z,s,i,h):
    f=lambda q:P(q,s,i); n=np.cross(d(f,z,h,1),d(f,z,h,1j),axis=0); return n/np.sqrt((n*n).sum(0))
n=90;x,w=np.polynomial.legendre.leggauss(n);r=(x+1)/2;ph=(np.arange(2*n)+.37)*np.pi/n
R,F=np.meshgrid(r,ph,indexing='ij');z=R*np.exp(1j*F);wt=(w/2)[:,None]*np.pi/n*R;h=2e-3
for s in (0,.05,.3,.5,1):
    T=0;K=0;V=[]
    for i in (0,1):
        f=lambda q:P(q,s,i);a,b=d(f,z,h,1),d(f,z,h,1j);g=lambda q:nrm(q,s,i,h);na,nb=d(g,z,h,1),d(g,z,h,1j)
        E,FF,G=(a*a).sum(0),(a*b).sum(0),(b*b).sum(0);J=np.sqrt(E*G-FF**2)
        T+=(wt*(G*(na*na).sum(0)-2*FF*(na*nb).sum(0)+E*(nb*nb).sum(0))/J).sum()
        V.append((-1)**i*0+(wt*(f(z)*np.cross(a,b,axis=0)).sum(0)).sum()/3)
    print(s,'W/pi',T/4/np.pi+2,'signed vol',sum(V))
q=np.random.default_rng(0).normal(size=(2,50));q=q[0]+1j*q[1];Y=P(q,0,0);S=P(1j/q.conj(),0,0);print('sym err',abs(S-np.array([-Y[1],Y[0],Y[2]])).max())
