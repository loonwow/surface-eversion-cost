"""Same basis and grid as flow.Grid, but transforms done theta-then-phi (separable), much faster at high L."""
import sys, numpy as np
sys.path.insert(0,'')
from flow import legendre
class Op:
    def __init__(s, A, T, ci, L, tr=False): s.A,s.T_,s.ci,s.L,s.tr = A,T,ci,L,tr   # A[m,t,l]; T[f,2m or 2m+1]
    @property
    def T(s): return Op(s.A,s.T_,s.ci,s.L,not s.tr)
    def __matmul__(s, x):
        L=s.L; one = x.ndim==1; x = x[:,None] if one else x; k=x.shape[1]; nt=s.A.shape[1]; nf=s.T_.shape[0]
        if not s.tr:
            C = np.zeros((2*(L+1)*(L+1), k)); C[s.ci] = x                     # index (m,l,trig)
            H = np.matmul(s.A, C.reshape(L+1, L+1, 2*k))                      # m,t,(trig,k)
            H = H.reshape(L+1,nt,2,k).transpose(0,2,1,3).reshape(2*(L+1), nt*k)
            out = (s.T_@H).reshape(nf,nt,k).transpose(1,0,2).reshape(nt*nf,k)
        else:
            H = s.T_.T@x.reshape(nt,nf,k).transpose(1,0,2).reshape(nf,nt*k)
            H = H.reshape(L+1,2,nt,k).transpose(0,2,1,3).reshape(L+1,nt,2*k)
            out = np.matmul(s.A.transpose(0,2,1), H).reshape(-1,k)[s.ci]
        return out[:,0] if one else out
class FGrid:
    def __init__(s, L, nt, nf):
        x, w = np.polynomial.legendre.leggauss(nt); st = np.sqrt(1-x*x); th = np.arccos(x)
        ph = 2*np.pi*(np.arange(nf)+0.5)/nf
        s.th = np.repeat(th, nf); s.ph = np.tile(ph, nt); s.w = np.repeat(w/st, nf)*2*np.pi/nf
        P = legendre(L, x); A = np.zeros((3,L+1,nt,L+1)); ci=[]; deg=[]
        for l in range(L+1):
            for m in range(l+1):
                p=P[l,m]; dp=(l*x*p-(np.sqrt((2*l+1)*(l*l-m*m)/(2*l-1))*P[l-1,m] if l>m else 0))/st
                k = 1 if m==0 else np.sqrt(2)
                A[0,m,:,l]=k*p; A[1,m,:,l]=k*dp; A[2,m,:,l]=k*(-x/st*dp-(l*(l+1)-m*m/st**2)*p)
                for tr in ([0,1] if m else [0]): ci.append((m*(L+1)+l)*2+tr); deg.append(l)
        ms=np.arange(L+1); a=np.outer(ph,ms); T=[np.zeros((nf,2*(L+1))) for _ in range(3)]
        T[0][:,::2]=np.cos(a); T[0][:,1::2]=np.sin(a); T[1][:,::2]=-ms*np.sin(a); T[1][:,1::2]=ms*np.cos(a); T[2]=-np.repeat(ms*ms,2)*T[0]
        ci=np.array(ci); s.deg=np.array(deg)
        s.B=[Op(A[i],T[j],ci,L) for i,j in [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]]
if __name__=='__main__':
    from flow import Grid, energy; import time
    L=20; a=Grid(L,48,96); b=FGrid(L,48,96); r=np.random.default_rng(0); c=r.normal(size=(441,3)); x=r.normal(size=(4608,3))
    print(max(abs(p@c-q@c).max() for p,q in zip(a.B,b.B)), max(abs(p.T@x-q.T@x).max() for p,q in zip(a.B,b.B)), abs(a.deg-b.deg).max())
    c=c/(1+a.deg[:,None])**3
    for g in (a,b):
        t=time.time(); [energy(g,c) for _ in range(20)]; print((time.time()-t)/20, energy(g,c)[0])
