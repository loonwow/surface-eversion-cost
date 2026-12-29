import numpy as np, sys
def ev(g,c,u,v):                       # evaluate basis at arbitrary points: rebuild with same ordering
    M=g.M; cols=[]
    for m in range(0,M+1):
        for n in range(-M,M+1):
            if m==0 and n<0: continue
            ph=m*u+n*v; k=1/(2*np.pi) if m==n==0 else 1/(np.sqrt(2)*np.pi)
            for s in (0,1):
                if m==0 and n==0 and s==1: continue
                a,b=(np.cos(ph),-np.sin(ph)) if s==0 else (np.sin(ph),np.cos(ph)); cols.append((k*a,k*m*b,k*n*b))
    A=[np.stack([q[i] for q in cols],1) for i in range(3)]; return [a@c for a in A]
def link(P,Q):
    a=P[None]-Q[:,None]; dP=(np.roll(P,-1,0)-np.roll(P,1,0))/2; dQ=(np.roll(Q,-1,0)-np.roll(Q,1,0))/2
    return (np.cross(dP[None],dQ[:,None])*a).sum(2).__truediv__(np.linalg.norm(a,axis=2)**3).sum()/(4*np.pi)
def lmat(g,c,eps=.05,N=1500):
    """L[x,y]=lk(loop x, loop y pushed off along +normal) for x,y in (u-loop, v-loop); only for embedded shapes"""
    t=2*np.pi*np.arange(N)/N; o=0*t; out=np.zeros((2,2)); size=np.sqrt(np.sum((g.B[0]@c)**2)/len(g.w)); 
    cur=[(t,o+.3),(o+1.1,t)]; cur2=[(t,o+.3),(o+1.1,t)]
    for i in(0,1):
        for j in(0,1):
            P=ev(g,c,*cur[i])[0]; f,fu,fv=ev(g,c,*cur2[j]); n=np.cross(fu,fv); n/=np.linalg.norm(n,axis=1)[:,None]
            out[i,j]=link(P,f+eps*size*n)
    return out
def meridian(L):
    """loop bounding inside. L as integers; with normal outward meridian m has L[m,.]=0, longitude l has L[.,l]=0"""
    from itertools import product
    v=[(a,b) for a,b in product(range(-4,5),repeat=2) if np.gcd(a,b)==1 and (a,b)>(0,0)]
    left=[x for x in v if np.all(np.array(x)@L==0)]; right=[x for x in v if np.all(L@np.array(x)==0)]
    return left,right
