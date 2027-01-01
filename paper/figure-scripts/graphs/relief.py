# The landscape around the path as a shaded block, seen from the front and a little from above.
# Reads land.npz (from d4.py) and curve.txt (from d1.py).  Writes land3d.png and, in the units of
# that picture, landpath.dat, ridge.dat and block.dat; prints the coordinates that paper.tex uses
# for the scales and labels.  Ordinary numerics (numpy only); the drawing only illustrates.
# Optional arguments: height of the eye in degrees, its distance, sideways scale, height scale.
import numpy as np, sys
from png import png, hx
pi=np.pi
ARG=[float(v) for v in sys.argv[1:]]+[36,4.6,1.08,.05][len(sys.argv)-1:]
TH,D,B,CZ=ARG[0]*pi/180,ARG[1],ARG[2],ARG[3]   # height of the eye, its distance, sideways scale, height scale
FLOOR,Z0=4.,CZ*6                               # the block stands on 4 pi; the eye looks at the height 10 pi
R,SS=760,2                                     # pixels for one unit of the picture, oversampling
BANDS=['0A2A58','0E3D7E','1757AC','257DE0','519CED','84B9F3','F3D9B8','E8A868','CC6F2C']
def proj(x,u,w):   # picture x, picture y, distance from the eye; x runs from -1 to 1
    X,Y,Z=np.broadcast_arrays(np.asarray(x,float),B*np.asarray(u,float),CZ*(np.asarray(w,float)-FLOOR)-Z0)
    zc=D+Y*np.cos(TH)-Z*np.sin(TH); return np.stack([X*D/zc,(Y*np.sin(TH)+Z*np.cos(TH))*D/zc,zc],-1)
def load(um=.601):
    L=np.load('land.npz'); X,U,W=L['X'],L['U'],L['W']; sel=abs(U)<=um
    print('drawn part: largest energy %.2f pi, largest difference between the two grids %.3f pi'%(W[:,sel].max(),L['E'][:,sel].max()))
    return np.concatenate([-X[:0:-1],X]),U[sel],np.concatenate([W[:0:-1],W])[:,sel]
def raster(P,T,A,wd,ht):
    zb=np.full((ht,wd),np.inf); out=np.zeros((ht,wd,A.shape[1])); hit=np.zeros((ht,wd),bool)
    for t in T:
        p=P[t]; x0=max(int(np.floor(p[:,0].min())),0); x1=min(int(np.ceil(p[:,0].max()))+1,wd); y0=max(int(np.floor(p[:,1].min())),0); y1=min(int(np.ceil(p[:,1].max()))+1,ht)
        if x1<=x0 or y1<=y0: continue
        d=(p[1,1]-p[2,1])*(p[0,0]-p[2,0])+(p[2,0]-p[1,0])*(p[0,1]-p[2,1])
        if abs(d)<1e-9: continue
        gx,gy=np.meshgrid(np.arange(x0,x1)+.5,np.arange(y0,y1)+.5)
        a=((p[1,1]-p[2,1])*(gx-p[2,0])+(p[2,0]-p[1,0])*(gy-p[2,1]))/d; b=((p[2,1]-p[0,1])*(gx-p[2,0])+(p[0,0]-p[2,0])*(gy-p[2,1]))/d; c=1-a-b
        a,b,c=a/p[0,2],b/p[1,2],c/p[2,2]; z=1/(a+b+c)   # weights divided by the distance: right for a picture in perspective
        m=(a>=-1e-6)&(b>=-1e-6)&(c>=-1e-6)&(z<zb[y0:y1,x0:x1])
        if not m.any(): continue
        zb[y0:y1,x0:x1][m]=z[m]; hit[y0:y1,x0:x1][m]=True
        out[y0:y1,x0:x1][m]=((a[...,None]*A[t[0]]+b[...,None]*A[t[1]]+c[...,None]*A[t[2]])*z[...,None])[m]
    return out,hit
def quads(n,m,o=0):  # triangles of an n by m sheet of points numbered row by row
    i,j=np.meshgrid(np.arange(n-1),np.arange(m-1),indexing='ij'); a=(o+i*m+j).ravel(); return np.concatenate([np.stack([a,a+m,a+1],1),np.stack([a+1,a+m,a+m+1],1)])
if __name__=='__main__':
    x,u,W=load(); n,m=W.shape; XX,UU=np.meshgrid(x,u,indexing='ij')
    # light from the upper left: the slope of the drawn block sets the brightness
    gx_=np.gradient(CZ*W,x,axis=0); gu_=np.gradient(CZ*W,B*u,axis=1); nrm=np.stack([-gx_,-gu_,np.ones_like(W)],-1); nrm/=np.linalg.norm(nrm,axis=-1)[...,None]
    lt=np.array([-.45,-.35,.82]); lt/=np.linalg.norm(lt); sh=.80+.32*np.clip(nrm@lt,0,1)
    S=proj(XX,UU,W).reshape(-1,3); A=np.stack([W.ravel(),sh.ravel(),np.zeros(n*m)],1); T=[quads(n,m)]
    o=len(S); ws=W[:,0]; S=np.concatenate([S,proj(x,u[0],ws),proj(x,u[0],0*ws+FLOOR)])        # the front wall
    A=np.concatenate([A,np.stack([ws,0*ws+1,0*ws+1],1),np.stack([0*ws+FLOOR,0*ws+1,0*ws+1],1)]); T.append(quads(2,n,o)); T=np.concatenate(T)
    lo=S[:,:2].min(0)-.02; hi=S[:,:2].max(0)+.02; wd,ht=[SS*int(np.ceil(v*R)) for v in hi-lo]; hi=lo+np.array([wd,ht])/(R*SS)
    P=np.stack([(S[:,0]-lo[0])*R*SS,(hi[1]-S[:,1])*R*SS,S[:,2]],1); out,hit=raster(P,T,A,wd,ht)
    Wp,shp,wall=out[...,0],out[...,1],out[...,2]>.5
    band=np.clip(((Wp-4)//2).astype(int),0,8); C=np.array([hx(c) for c in BANDS]); img=C[band]*shp[...,None]; img[wall]=224.
    edge=np.zeros_like(hit)   # lines where the energy passes a multiple of 2 pi
    e=(band[:,1:]!=band[:,:-1])&(wall[:,1:]==wall[:,:-1])&hit[:,1:]&hit[:,:-1]; edge[:,1:]|=e; e=(band[1:]!=band[:-1])&(wall[1:]==wall[:-1])&hit[1:]&hit[:-1]; edge[1:]|=e
    img[edge&~wall]*=.80; img[edge&wall]=150.; img[~hit]=255
    png('land3d.png',np.clip(img,0,255).reshape(ht//SS,SS,wd//SS,SS,3).mean((1,3)).round().astype(np.uint8)); print('picture',wd//SS,'x',ht//SS,'pixels')
    def wr(fn,blocks): open(fn,'w').write('\n\n'.join('\n'.join(f'{a:.5f} {b:.5f}' for a,b in q[:,:2]) for q in blocks)+'\n')
    C_=np.loadtxt('curve.txt'); s_,w_=C_[:,1],C_[:,2]; xp=np.arctan(s_/1.8)*2/pi
    px=np.concatenate([[-1],-xp[:0:-1],xp,[1]]); pw=np.concatenate([[4],w_[:0:-1],w_,[4]]); wr('landpath.dat',[proj(px,0,pw)])
    wr('ridge.dat',[proj(0,u,W[n//2])])
    f0,f1=np.array([-1.,-1.]),np.array([1.,1.]); fw=lambda i:np.array([FLOOR,W[i,0]])
    wr('block.dat',[proj(x,u[0],W[:,0]),proj(x,u[-1],W[:,-1]),proj(1,u,W[-1]),proj(-1,u,W[0]),np.concatenate([proj(f0,u[0],fw(0))[::-1],proj(f1,u[0],fw(-1))])])
    q=lambda a,b,w:'(%.4f,%.4f)'%tuple(proj(a,b,w)[:2]); iw=lambda uu:np.interp(uu,u,W[-1])
    print('% picture: lower left corner',q(0,0,0)[:0]+'(%.4f,%.4f)'%tuple(lo),'width %.4f'%(hi[0]-lo[0]),'height %.4f'%(hi[1]-lo[1]))
    print('\\draw[sc] '+q(-1,u[0],4)+'--'+q(-1,u[0],20)+';')
    for w in (4,8,12,16,20): print('\\draw[sc] '+q(-1,u[0],w)+'--++(-2.5pt,0) node[left,lb]{$%d\\pi$};'%w)
    for xx,l in ((-1,'-\\infty'),(-.323,'-1'),(0,'0'),(.323,'1'),(1,'\\infty')): print('\\draw[sc] '+q(xx,u[0],4)+'--++(0,-2.5pt) node[below,lb]{$%s$};'%l)
    for uu,lab in ((-.5,'-\\frac12'),(0,'0'),(.5,'\\frac12')): print('\\draw[sc] '+q(1,uu,iw(uu))+'--++(2.5pt,0) node[right,lb]{$%s$};'%lab)
    print('pass',q(0,0,16),'left end',q(-1,0,4),'right end',q(1,0,4),'back corners',q(-1,u[-1],W[0,-1]),q(1,u[-1],W[-1,-1]),'front corners',q(-1,u[0],4),q(1,u[0],4),'top of the back',q(0,u[-1],W[n//2,-1]))
