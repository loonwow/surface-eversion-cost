"""Pictures of F_s for the paper (ordinary numerics). usage: shapes.py out.png s..."""
import numpy as np,sys
from PIL import Image,ImageDraw
S=1000; L=[list(map(int,l.split())) for l in open('/tmp/x/one/coeffs.txt')]
def surf(s,nt=440,nf=800):
    t=np.linspace(1e-4,np.pi-1e-4,nt)[:,None]; p=np.linspace(0,2*np.pi,nf)[None,:]; x,y,z=np.sin(t)*np.cos(p),np.sin(t)*np.sin(p),np.cos(t)*np.ones_like(p)
    w=(x+1j*y)/(1+z); D=w**4+2*np.sqrt(3)*w**2-1; n=np.array([1j*(w**3-w),w**3+w,.5j*(w**4+1)]); al=1/(1+abs(w)**2)**4
    A=(n*D.conj()).real; A[2]+=.5*abs(D)**2; Ds=w**4-2*np.sqrt(3)*w**2-1; C=(abs(n)**2).sum(0)/2-(Ds*D.conj()).real/8+(n[2]*D.conj()).real+abs(D)**2/4
    f=A/C*(1-s*s)
    for k,i,j,l,*c in L:
        q=s**5 if k==4 else (1-s*s)*(1.5*s)**k
        f=f+np.multiply.outer(np.array(c)/65536,q*x**i*y**j*z**l)
    return np.moveaxis(f,0,-1)
def draw(P,cut,scale):
    a,b=np.radians(28),np.radians(-62)
    P=P-(P.reshape(-1,3).max(0)+P.reshape(-1,3).min(0))/2
    Rz=np.array([[np.cos(a),-np.sin(a),0],[np.sin(a),np.cos(a),0],[0,0,1]]); Rx=np.array([[1,0,0],[0,np.cos(b),-np.sin(b)],[0,np.sin(b),np.cos(b)]]); P=P@Rz.T@Rx.T/scale
    q=np.stack([P[:-1,:-1],P[1:,:-1],P[1:,1:],P[:-1,1:]],2).reshape(-1,4,3); m=q.mean(1); n=np.cross(q[:,2]-q[:,0],q[:,3]-q[:,1]); ln=np.linalg.norm(n,axis=1); k=ln>1e-14
    if cut: k&=m[:,2]<0.0
    q,m,n=q[k],m[k],n[k]/ln[k][:,None]; o=np.argsort(m[:,2]); im=Image.new('RGB',(S,S),'white'); d=ImageDraw.Draw(im)
    f=n[:,2]>0; nn=np.where(f[:,None],n,-n); La=np.array([.35,.45,.82]); h=np.array([.2,.3,.93]); sh=.35+.65*np.clip(nn@La,0,1); sp=45*np.clip(nn@h,0,1)**24
    col=np.clip(np.where(f[:,None],[70,130,190],[226,130,70])*sh[:,None]+sp[:,None],0,255).astype(int); px=(q[:,:,0]*.47+.5)*S; py=(.5-q[:,:,1]*.47)*S
    c=np.stack([px,py],2)
    for i in o:
        g=c[i]; e=g+np.sign(g-g.mean(0))*.6; d.polygon([tuple(v) for v in e],fill=tuple(col[i]))
    return im.resize((S//2,S//2),Image.LANCZOS)
if __name__=="__main__":
    ss=list(map(float,sys.argv[2:])); ims=[]
    for cut in (0,1):
        for s in ss:
            P=surf(s); r=np.linalg.norm(P.reshape(-1,3)-(P.reshape(-1,3).max(0)+P.reshape(-1,3).min(0))/2,axis=1).max(); ims.append(draw(P,cut,r*1.02))
    w=S//2; n=len(ss); W=Image.new('RGB',(n*w,2*w),'white')
    for i,m in enumerate(ims): W.paste(m,((i%n)*w,(i//n)*w))
    W.save(sys.argv[1])
