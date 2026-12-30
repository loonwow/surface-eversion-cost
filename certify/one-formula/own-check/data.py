import sys,numpy as np
sys.path.insert(0,'/tmp/x/one')
import plan as P
pi=np.pi
def w(f,rows): open(f,'w').write('\n'.join(' '.join('%.6g'%x for x in r) for r in rows)+'\n')
S=np.linspace(0,1,101); V=[P.W1(s) for s in S]
w('flip.dat',[(-s,v[0]/pi) for s,v in list(zip(S,V))[:0:-1]]+[(s,v[0]/pi) for s,v in zip(S,V)])
w('slope.dat',[(s,v[1]/pi) for s,v in zip(S,V)])
print('max slope*',max(v[1]/s/(1-s) for s,v in list(zip(S,V))[1:-1]))
# last stretch: old line and variants. pieces: Psi, C's, Q
import ref_numeric as rn
from ref_numeric import J
def raw(nr=60,m=80):
    g,ww=np.polynomial.legendre.leggauss(nr);r=(g+1)/2;th=np.arange(m)*2*np.pi/m
    R,T=np.meshgrid(r,th,indexing='ij');x,y=R*np.cos(T),R*np.sin(T);z=0*x;res=[]
    for inv in (0,1):
        X=J(x,z+1,z,z,z,z);Y=J(y,z,z+1,z,z,z)
        rn.L=[l for l in P.L0 if l[0] in(1,2,3)];P1=rn.surf(X,Y,1.,inv);rn.L=[]
        P0=rn.surf(X,Y,1.,inv)
        co=[]
        for d in range(3):
            row=[0,0,0]; L=[]
            e=[0,0,0]; e[d]=1
            rn.L=[(1,*e,65536,0,0)]; o=rn.surf(X,Y,1.,inv); co.append(np.array([(o[0]-P0[0]).c[i]+z for i in range(6)]))
        A=np.array([[c.c[i]+z for i in range(6)] for c in P1]); res.append((A,np.array(co),R*ww[:,None]/2*2*np.pi/m))
    return res
RR=raw()
def en(lam,M,mu): # W of lam*P1+mu*M p
    t=0
    for A,c,w0 in RR:
        f=lam*A+mu*np.einsum('ij,jkab->ikab',M,c);_,x,y,xx,xy,yy=[f[:,i] for i in range(6)]
        n=np.cross(x,y,axis=0);g=(n*n).sum(0);d=lambda a,b:(a*b).sum(0)
        m=d(y,y)*d(xx,n)-2*d(x,y)*d(xy,n)+d(x,x)*d(yy,n); t+=(m*m/4/g**2.5*w0).sum()
    return t/pi
def ref(deg): a=np.radians(deg); return np.array([[np.cos(a),np.sin(a),0],[np.sin(a),-np.cos(a),0],[0,0,-1]])
T=np.linspace(0,1,61)
old=np.degrees(np.arctan2(15,8)); r=44950*17/65536
w('line.dat',[(t,en(1-t,ref(old),t*r)) for t in T])
rows=[]
for a in np.arange(old-70,old+71,5):
    e=[en(1-t,ref(a),t*r) for t in T]; rows.append((a,min(max(e),20))); 
w('turn.dat',rows); print([(round(a),round(m,3)) for a,m in rows]); 
for q in (.02,.1,1,10,100):
    e=[en(1-t,ref(old),t*r*q) for t in T];print('size',q,max(e),max(np.diff(e)))
e=[en(1-t,ref(90),t*r) for t in T];print('90deg',max(e),max(np.diff(e)))
