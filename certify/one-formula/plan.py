import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
# UNTRUSTED planner for F_s (floats allowed). Everything it chooses is checked by cert + onepath.py
import sys,math,numpy as np
import ref_numeric as rn
from ref_numeric import J
from assemble import Rule,Fr,NJ
rn.L=[l for l in rn.L]; L0=rn.L
def pieces(nr=54,m=64):
    g,w=np.polynomial.legendre.leggauss(nr);r=(g+1)/2;th=np.arange(m)*np.pi/m
    R,T=np.meshgrid(r,th,indexing='ij');x,y=R*np.cos(T),R*np.sin(T);z=0*x;res=[]
    for inv in (0,1):
        X=J(x,z+1,z,z,z,z);Y=J(y,z,z+1,z,z,z);ps=[]
        rn.L=[];ps.append(rn.surf(X,Y,1,inv))
        for k in (1,2,3,4): rn.L=[l for l in L0 if l[0]==k];o=rn.surf(X,Y,1,inv);ps.append([a-b for a,b in zip(o,ps[0])])
        A=[np.array([[c.c[i]+z for i in range(6)] for c in p]) for p in ps]
        P,a,b,c,q=A
        res.append((np.array([P,1.5*a,2.25*b-P,3.375*c-1.5*a,-2.25*b,q-3.375*c]),R*w[:,None]/2*np.pi/m*2))
    return res
PP=pieces()
def pm(a,b):
    o=np.zeros((a.shape[0]+b.shape[0]-1,)+a.shape[1:])
    for i in range(a.shape[0]):
        for j in range(b.shape[0]): o[i+j]+=a[i]*b[j]
    return o
def shift(P,s):
    P=P.copy();n=len(P)
    for i in range(n-1):
        for j in range(n-2,i-1,-1): P[j]=P[j]+s*P[j+1]
    return P
def gM(P):
    _,x,y,xx,xy,yy=[P[:,:,i] for i in range(6)]
    dot=lambda a,b:sum(pm(a[:,i],b[:,i]) for i in range(3))
    n=np.stack([pm(x[:,(i+1)%3],y[:,(i+2)%3])-pm(x[:,(i+2)%3],y[:,(i+1)%3]) for i in range(3)],1)
    E,F,G=dot(x,x),dot(x,y),dot(y,y)
    return dot(n,n),pm(E,dot(yy,n))-2*pm(F,dot(xy,n))+pm(G,dot(xx,n))
def W1(s): # W and W'
    a=b=0
    for P,w in PP:
        g,M=gM(shift(P,s)[:2]);a+=(M[0]**2/4/g[0]**2.5*w).sum();b+=((M[0]*M[1]/2/g[0]**2.5-2.5*M[0]**2/4*g[1]/g[0]**3.5)*w).sum()
    return a,b
def disc(s):
    S=[(gM(shift(P,s)),w) for P,w in PP];lo,hi=0,.4
    for _ in range(14):
        m=(lo+hi)/2
        if all((g[0]>sum(abs(g[k])*m**k for k in range(1,len(g)))).all() for (g,M),w in S): lo=m
        else: hi=m
    def B(r): return sum((sum(abs(M[k])*r**k for k in range(len(M)))**2/4/(g[0]-sum(abs(g[k])*r**k for k in range(1,len(g))))**2.5*w).sum() for (g,M),w in S)
    return lo,B
if __name__=='__main__':
    for s in np.linspace(0,1,21):
        a,b=W1(s);r,B=disc(s);print('%.2f W=%.4fpi W1=%.3f rad=%.4f B(.7r)=%.0f'%(s,a/np.pi,b,r,B(.7*r)),flush=True)
