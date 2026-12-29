import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import sys; sys.path.insert(0,'.')
import numpy as np, ref_numeric as rn
from ref_numeric import *
def parts(nr=160,m=256):
    g,w=np.polynomial.legendre.leggauss(nr);r=(g+1)/2;th=np.arange(m)*np.pi/m
    R,T=np.meshgrid(r,th,indexing='ij');x,y=R*np.cos(T),R*np.sin(T);z=0*x;res=[]
    for inv in (0,1):
        X=J(x,z+1,z,z,z,z);Y=J(y,z,z+1,z,z,z)
        L0=rn.L
        ps=[]
        rn.L=[];ps.append(surf(X,Y,1,inv))
        for k in (1,2,3):
            rn.L=[l for l in L0 if l[0]==k];o=surf(X,Y,1,inv);ps.append([a-b for a,b in zip(o,ps[0])])
        rn.L=L0
        res.append((np.array([[[c.c[i]+z for i in range(6)] for c in p] for p in ps]),R*w[:,None]/2*np.pi/m*2))
    return res # [k][comp][jet][..]
PP=parts()
def pm(a,b): # poly in s axis 0
    o=np.zeros((a.shape[0]+b.shape[0]-1,)+a.shape[1:])
    for i in range(a.shape[0]):
        for j in range(b.shape[0]): o[i+j]+=a[i]*b[j]
    return o
def shift(P,s):
    a,b,c,d=P; return np.array([a+s*b+s*s*c+s**3*d,b+2*s*c+3*s*s*d,c+3*s*d,d])
def gM(P):
    _,x,y,xx,xy,yy=[P[:,:,i] for i in range(6)]
    dot=lambda a,b:sum(pm(a[:,i],b[:,i]) for i in range(3))
    n=np.stack([pm(x[:,(i+1)%3],y[:,(i+2)%3])-pm(x[:,(i+2)%3],y[:,(i+1)%3]) for i in range(3)],1)
    E,F,G=dot(x,x),dot(x,y),dot(y,y)
    return dot(n,n),pm(E,dot(yy,n))-2*pm(F,dot(xy,n))+pm(G,dot(xx,n))
if __name__=='__main__':
  for s in np.linspace(0,1,21):
    row=[]
    for f in (1,.7,.5):
        Rm=9
        S=[(gM(shift(P,s)),w) for P,w in PP]
        def ok(R):
            return all((g[0]>sum(abs(g[k])*R**k for k in range(1,13))).all() for (g,M),w in S)
        lo,hi=0,1
        for _ in range(25):
            mid=(lo+hi)/2
            if ok(mid): lo=mid
            else: hi=mid
        break
    B=[]
    for q in (.8,.6,.4,0):
        R=lo*q;B.append(sum((sum(abs(M[k])*R**k for k in range(16))**2/4/(g[0]-sum(abs(g[k])*R**k for k in range(1,13)))**2.5*w).sum() for (g,M),w in S)/np.pi)
    # true root dist
    print("%.2f R=%.4f mingrel"%(s,lo),B,min(g[0].min() for (g,M),w in S),flush=True)
