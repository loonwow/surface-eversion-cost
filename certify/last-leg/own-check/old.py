import sys;sys.argv=['x','90'];sys.path.insert(0,'/tmp/w')
import mine
from mine import *
d=np.load('/mnt/project-files/eversion-paper/certify/nodes.npz')['c']
m=[(i,j,k) for k in(0,1) for i in range(6) for j in range(6) if i+j+k<=5]
def path(A,B): # Psi + A + t(B-A): put as C1=A-part const
    mine.co[:]=[[k,*m[q],*(X[q]*65536)] for k,X in ((1,B-A),(2,A)) for q in range(36) if X[q].any()]
    base=[surf(Z,O),surf(O,Z)]
    def f(t):
        T=0;g0=9
        for q in base:
            de,g,_=dens([q[0][c]+t*q[1][c]+q[2][c] for c in range(3)]);T+=(de*Wt).sum();g0=min(g0,(np.sqrt(g)/R*(1+R*R)**2/4).min())
        return T/np.pi,g0
    return f
for L in range(4):
    f=path(d[L],d[L+1]);v=[f(t) for t in np.linspace(0,1,21)]
    print('leg',L,'start/end',v[0][0],v[-1][0],'max after t>0',max(x[0] for x in v[1:]),'min area',min(x[1] for x in v))
    if L==0: print('  (W-16)*pi/t^2 at .05,.1875',[(f(t)[0]-16)*np.pi/t/t for t in (.05,.1,.1875)])
