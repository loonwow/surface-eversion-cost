"""Sabotage tests. Writes node files for paths that MUST be rejected, runs all three checkers' engines on them, and compares with a separate
plain floating-point energy (quad.py's formula). usage: sabo.py"""
import numpy as np,sys,subprocess,re,os
sys.argv=['x']; src=open('../certify/second/quad.py').read().split("d=load('nodes.txt')")[0]; exec(src)
MON=[(i,j,k) for k in (0,1) for i in range(6) for j in range(6-i) if i+j+k<=5]
d=load('nodes.txt'); arr=lambda n:np.array([d[n][m] for m in MON]); N=[arr(n) for n in range(5)]
MASK=np.stack([[(i+j)%2==1]*2+[(i+j)%2==0] for i,j,k in MON]).astype(float)
def write(fn,a,b):
    with open(fn,'w') as f:
        for n,c in enumerate((a,b)):
            for m,r in zip(MON,c): f.write(f"{n} {m[0]} {m[1]} {m[2]} "+" ".join(float(x).hex() for x in r)+"\n")
def E(c,**k): return W({m:list(r) for m,r in zip(MON,c)},**k)
def smooth(rng,s):                                # random polynomial, half-turn symmetric, damped in degree
    return rng.normal(size=(36,3))*MASK*np.array([[2.**-(i+j+k)] for i,j,k in MON])*s
def ptd(p,v):                                     # derivative of monomials along tangent v at p
    x,y,z=p; r=[]
    for i,j,k in MON:
        g=np.array([i*x**max(i-1,0)*y**j*z**k if i else 0,j*x**i*y**max(j-1,0)*z**k if j else 0,x**i*y**j*k if k else 0]); r.append(g@v)
    return np.array(r)
def Psi(p):
    w=(p[0]+1j*p[1])/(1+p[2]); D=w**4+2*np.sqrt(3)*w**2-1; X=np.array([(1j*(w**3-w)/D).real,((w**3+w)/D).real,(.5j*(w**4+1)/D).real+.5]); return X/(X@X)
RD=np.zeros((36,3))
for c_,m_ in enumerate(((1,0,0),(0,1,0),(0,0,1))): RD[MON.index(m_),c_]=1.
def killer(base,p,dirs,ps=1):
    """smallest symmetric polynomial change P (weighted to low degree) with d(Psi+base+P)=0 at p along each tangent in dirs"""
    h=1e-3; w=np.array([2.**-(i+j+k) for i,j,k in MON]); rows=[]; rhs=[]
    nor=lambda q:q/np.linalg.norm(q); fd=lambda v:ps*sum(c*(Psi(nor(p+k*h*v))-Psi(nor(p-k*h*v))) for k,c in ((1,4/5),(2,-1/5),(3,4/105),(4,-1/280)))/h
    A=np.array([ptd(p,v) for v in dirs]); B=np.array([-fd(v)-ptd(p,v)@base for v in dirs]); P=np.zeros((36,3))
    for c in range(3): m=MASK[:,c]*w; P[:,c]=m*np.linalg.lstsq(A*m,B[:,c],rcond=None)[0]
    return P
def frame(p): a=np.cross(p,[.3,.5,.81]); a/=np.linalg.norm(a); return a,np.cross(p,a)
if __name__=="__main__":
    from multiprocessing import Pool
    rng=np.random.default_rng(2026); os.makedirs('sab',exist_ok=True); J=[]; f=lambda c:E(c,h=.03,M=384,L=7.)
    # A: paths with one hidden broken instant at t0 (a point where the surface loses its tangent plane)
    for q in range(12):
        base=N[4] if q>=8 else RD; PS=int(q>=8); t0=[.37,.61,.43,.29][q%4]; best=None      # among 400 random points take one of the gentlest breaks not used yet
        for _ in range(400):
            p=rng.normal(size=3); p/=np.linalg.norm(p); a,b=frame(p); an=rng.uniform(0,np.pi); P=killer(base,p,[a,b] if q in(0,1,8,9) else [a*np.cos(an)+b*np.sin(an)],PS)
            g=np.abs(P*np.array([[i+j+k] for i,j,k in MON])).sum()
            if best is None or g<best[0]: best=(g,P)
        P=best[1]; write(f'sab/A{q}.txt',base,base+P/t0)
        f1=lambda c:E(c,psi=PS,h=.03,M=384,L=7.); s=[f1(base+P/t0*t) for t in (0,.25,.5,.75,1)]; k=int(t0*16)
        s+=[f1(base+P/t0*t) for t in (t0-.02,t0-.003)]
        J.append(('A',q,k,16,t0,s))
    # B: paths that really go over 16pi while staying immersed as far as sampling can tell
    for q in range(8):
        S=smooth(rng,.5); write(f'sab/B{q}.txt',N[1],N[1]+S); k=int(rng.integers(0,16)); s=[f(N[1]+S*(k+x)/16) for x in (0,.5,1)]; J.append(('B',q,k,16,None,s))
    # C: honest random surfaces of every energy level: bound must never fall below the separate estimate
    for q in range(24):
        c0=N[4] if q%2 else N[2]; S=smooth(rng,.06*(1+q%4)); write(f'sab/C{q}.txt',c0,c0+S); k=int(rng.integers(0,16)); s=[f(c0+S*(k+x)/16) for x in (0,.5,1)]; J.append(('C',q,k,16,None,s))
    import json; json.dump(J,open('sab/jobs.json','w'),default=float)
    for j in J: print(j[0],j[1],'k',j[2],'t0',j[4],np.round(j[5],3),flush=True)
