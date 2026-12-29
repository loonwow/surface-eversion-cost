import sys,numpy as np,subprocess,os
sys.path.insert(0,'/tmp/x'); from ref_numeric import surf,J,W
def pts(z,s):
    out=np.zeros((3,)+z.shape); 
    for inv in (0,1):
        k=(abs(z)>1)==bool(inv); w=np.where(inv,1/np.where(z==0,1,z),z)[k]; O=0*w.real
        o=surf(J(w.real,O,O,O,O,O),J(w.imag,O,O,O,O,O),s,inv)
        for i in range(3): out[i][k]=o[i].c[0]+O
    return out
def mesh(s,nr=500,nt=900):
    r=np.linspace(-9,9,nr); t=np.arange(nt)*2*np.pi/nt; R,Th=np.meshgrid(r,t,indexing='ij'); f=pts(np.exp(R+1j*Th),s).reshape(3,-1).T
    p0=pts(np.array([1e-9+0j]),s).T; p1=pts(np.array([1e9+0j]),s).T; Vv=np.concatenate([f,p0,p1])
    i,j=np.meshgrid(np.arange(nr-1),np.arange(nt),indexing='ij'); a=i*nt+j;b=i*nt+(j+1)%nt;c=a+nt;d=b+nt
    F=[np.stack([a,c,b],-1).reshape(-1,3),np.stack([b,c,d],-1).reshape(-1,3)];q=np.arange(nt)
    F+= [np.stack([0*q+nr*nt,q,(q+1)%nt],-1),np.stack([0*q+nr*nt+1,(nr-1)*nt+(q+1)%nt,(nr-1)*nt+q],-1)]; return Vv,np.concatenate(F).astype('i4')
def go(s,n):
    V,F=mesh(s); X,Y,Z=V[F[:,0]],V[F[:,1]],V[F[:,2]]; A=np.linalg.norm(np.cross(Y-X,Z-X),axis=1).sum()/2; vol=(X*np.cross(Y,Z)).sum()/6
    k=(4*np.pi/A)**.5; V=V*k; fn=f'/tmp/x/vol/m{os.getpid()}.bin'; open(fn,'wb').write(V.astype('f8').tobytes()+F.tobytes())
    o=subprocess.run(['/tmp/x/vol/vox',fn,str(len(V)),str(len(F)),str(n)],capture_output=True,text=True).stdout; os.remove(fn)
    v0=4*np.pi/3; ch=[]; wall=0
    for l in o.splitlines():
        w=l.split()
        if w[0]=='wall': wall=float(w[1])/v0
        else: ch.append((float(w[2])/v0,round(float(w[4])),[round(float(x)/1,2) for x in w[8:11]]))
    return A,vol*k**3/v0,wall,ch
if __name__=='__main__':
    n=int(sys.argv[1])
    for s in map(float,sys.argv[2:]):
        A,v,wall,ch=go(s,n); tot=sum(c[0] for c in ch)
        print(f's {s:.3f} n {n} area {A:.1f} signed {v:.4f} sealed(no wall) {tot:.4f} wall {wall:.4f}', ' '.join(f'[{c[0]:.4f} w{c[1]} {c[2]}]' for c in ch),flush=True)
