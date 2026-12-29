# signed volume, area, energy along the cubic path (ordinary numerics). Then the bounded space: volume of all points not joined to infinity, on a grid.
import sys; sys.path.insert(0,'/tmp/w/mono'); sys.argv=['x']
import numpy as np, trap
C=np.load('/tmp/w/cubic/cubic.npz')['C']; cs=lambda s:s*C[0]+s*s*C[1]+s**3*C[2]
def surf(c,h=.05,M=160,R=10):   # full circle
    n=int(R/h); r=(np.arange(-n,n)+.5)*h; t=(np.arange(M)+.5)*2*np.pi/M; r,t=np.meshgrid(r,t,indexing='ij'); e=2e-3
    w={-2:1/12,-1:-8/12,1:8/12,2:-1/12}
    f=trap.f(r,t,c); fr=sum(v*trap.f(r+a*e,t,c) for a,v in w.items())/e; ft=sum(v*trap.f(r,t+a*e,c) for a,v in w.items())/e
    N=np.cross(fr.T,ft.T).T; k=h*2*np.pi/M; return f,k*np.sum(f*N)/3,k*np.sum(np.sqrt((N**2).sum(0)))
if __name__=='__main__':
    out=[]
    for s in np.linspace(0,1,41):
        f,V,A=surf(cs(s)); W=trap.W(cs(s),.05,80); v=6*np.pi**.5*V/A**1.5; out.append((s,V,A,v,W))
        if round(s*40)%4==0: print('%.3f V %.4f A %.3f signed reduced volume %.5f W %.4fpi'%out[-1])
    o=np.array(out); np.savetxt('vol.txt',o); v=o[:,3]; print('monotone?',np.sign(np.diff(v)).min(),np.sign(np.diff(v)).max()); print(np.c_[o[:,0],v].round(4)[:14])
