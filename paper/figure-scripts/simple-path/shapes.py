"""Pictures of F_s for the paper (ordinary numerics). usage: shapes.py out.png q..."""
import numpy as np,sys
from PIL import Image,ImageDraw
from path import surf as F
S=1000
def surf(q,nt=440,nf=800):
    """q from -1 to 1 stands for s = q/(1-|q|)"""
    t=np.linspace(3e-3,np.pi-3e-3,nt)[:,None]; p=np.linspace(0,2*np.pi,nf)[None,:]
    return np.moveaxis(F(np.tan(t/2)*np.exp(1j*p),q/(1-abs(q)) if abs(q)<1 else 1e6*q),0,-1)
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
