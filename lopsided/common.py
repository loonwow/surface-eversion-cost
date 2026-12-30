import sys,time
sys.dont_write_bytecode=True
B=''; sys.path[:0]=[B+'certify',B]
import numpy as np, geom
C=np.load(B+'fit/certify_cubic/cubic.npz')['C']; N=np.load(B+'certify/nodes.npz')['c']*geom.MASK
def psi(P):
    out=np.zeros_like(P)
    for face,sel in (("z",P[:,2]>=0),("-z",P[:,2]<0)):
        q=P[sel].T; A,Cc=geom.psi_num_den(face,list(q),1.0,geom.S3); out[sel]=np.stack([a/Cc for a in A],1).real
    return out
def mono(P): return np.stack([P[:,0]**i*P[:,1]**j*P[:,2]**k for i,j,k in geom.MON],1)
# icosphere (needs sphere-shapes/, which is not included)
src=open('sphere-shapes/prep.py').read(); ico=src[src.index('t=(1+5**.5)/2'):src.index('P=np.array(V)')]
def mesh(lv):
    g={'np':np}; exec(ico.replace('range(5)',f'range({lv})'),g); return np.array(g['V']),np.array(g['F'])
def vol(X,F):
    X=X-X[F].mean((0,1))*0
    a,b,c=X[F[:,0]],X[F[:,1]],X[F[:,2]]; cr=np.cross(b-a,c-a); ar=np.linalg.norm(cr,axis=1)/2; A=ar.sum()
    o=(ar@(a+b+c)/3)/A; a,b,c=a-o,b-o,c-o
    return float(np.einsum('ij,ij->i',a,np.cross(b,c)).sum()/6*(4*np.pi/A)**1.5/(4*np.pi/3)), float(A)
def mob(X,d):
    q2=(X*X).sum(1); return (X+np.outer(q2,d))/(1+2*X@d+q2*(d@d))[:,None]
cub=lambda s:s*C[0]+s*s*C[1]+s**3*C[2]
def leg(a):
    k=min(int(a),3); return N[k]+(a-k)*(N[k+1]-N[k])
