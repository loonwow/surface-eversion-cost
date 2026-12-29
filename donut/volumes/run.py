# build first: gcc -O2 -o vox vox.c -lm ; then: python3 run.py GRID FRAME...
import sys,os,subprocess,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); d=np.load(H+'/../search/flip_path.npz'); C=d['c']; M=28
def b(x,der=0):
    m=np.arange(1,M+1); a=np.outer(x,m); C_,S=np.cos(a),np.sin(a); s=1/np.sqrt(np.pi); o=np.full((len(x),1),1/np.sqrt(2*np.pi))
    return np.hstack([o,s*C_,s*S])
def mesh(c,N):
    x=2*np.pi*np.arange(N)/N+.0013; B=b(x); V=(B@c@B.T).reshape(3,-1).T
    i,j=np.meshgrid(np.arange(N),np.arange(N),indexing='ij'); a=i*N+j; bb=((i+1)%N)*N+j; cc=i*N+(j+1)%N; dd=((i+1)%N)*N+(j+1)%N
    F=np.concatenate([np.stack([a,bb,cc],-1).reshape(-1,3),np.stack([bb,dd,cc],-1).reshape(-1,3)]).astype('i4'); return V,F
def go(c,n,N=600):
    V,F=mesh(c,N); V=V-V.mean(0); X,Y,Z=V[F[:,0]],V[F[:,1]],V[F[:,2]]
    A=np.linalg.norm(np.cross(Y-X,Z-X),axis=1).sum()/2; vol=(X*np.cross(Y,Z)).sum()/6; k=(4*np.pi/A)**.5; V=V*k
    fn=f'/tmp/m{os.getpid()}.bin'; open(fn,'wb').write(V.astype('f8').tobytes()+F.tobytes())
    o=subprocess.run([H+'/vox',fn,str(len(V)),str(len(F)),str(n)],capture_output=True,text=True).stdout; os.remove(fn)
    v0=4*np.pi/3; ch=[]; wall=0
    for l in o.splitlines():
        w=l.split()
        if w[0]=='wall': wall=float(w[1])/v0
        else: ch.append((float(w[2])/v0,int(round(float(w[4])))))
    return vol*k**3/v0,sum(c[0] for c in ch),sum(v*w for v,w in ch),wall,ch
if __name__=='__main__':
    n=int(sys.argv[1])
    for i in map(int,sys.argv[2:]):
        s,sealed,ws,wall,ch=go(C[i],n)
        print(i,n,round(float(d['W'][min(2*i,476)]),3),f'{s:.4f} {sealed:.4f} {ws:.4f} {wall:.4f}',';'.join(f'{v:.4f}:{w}' for v,w in ch),flush=True)
