import numpy as np, zlib, struct
def png(fn,rgb):  # rgb uint8 (h,w,3), row 0 = top
    h,w,_=rgb.shape; raw=b''.join(b'\0'+rgb[i].tobytes() for i in range(h)); c=lambda t,d:struct.pack('>I',len(d))+t+d+struct.pack('>I',zlib.crc32(t+d))
    open(fn,'wb').write(b'\x89PNG\r\n\x1a\n'+c(b'IHDR',struct.pack('>IIBBBBB',w,h,8,2,0,0,0))+c(b'IDAT',zlib.compress(raw,9))+c(b'IEND',b''))
hx=lambda c:np.array([int(c[i:i+2],16) for i in (0,2,4)],float)
def ramp(v,cols):  # v in [0,1]
    C=np.array([hx(c) for c in cols]); x=np.clip(v,0,1)*(len(C)-1); i=np.minimum(x.astype(int),len(C)-2); f=(x-i)[...,None]; return (C[i]*(1-f)+C[i+1]*f).round().astype(np.uint8)
def up(M,k):  # bilinear, nodes on the border
    a,b=M.shape; y=np.linspace(0,a-1,(a-1)*k+1); x=np.linspace(0,b-1,(b-1)*k+1); i=np.minimum(y.astype(int),a-2); j=np.minimum(x.astype(int),b-2); f=(y-i)[:,None]; g=(x-j)[None]
    return M[i][:,j]*(1-f)*(1-g)+M[i+1][:,j]*f*(1-g)+M[i][:,j+1]*(1-f)*g+M[i+1][:,j+1]*f*g
if __name__=='__main__':
    from fast import *
    L=np.load('land.npz'); U,W=L['U'],L['W']; sel=abs(U)<=.601; W=W[:,sel]; W=np.concatenate([W[:0:-1],W]).T[::-1]  # rows: sideways from top
    V=up(W,8); B=['0A2A58','0E3D7E','1757AC','257DE0','519CED','84B9F3','F3D9B8','E8A868','CC6F2C']
    png('top.png',np.array([hx(c) for c in B]).astype(np.uint8)[np.clip(((V-4)//2).astype(int),0,8)])
    NEW=np.array([7,5,1/3,4,2/3,3,5,3/16,1]); n,m=140,280; Z=1-(np.arange(n)+.5)/n*2; ph=(np.arange(m)+.5)/m*2*np.pi
    z,P=np.meshgrid(Z,ph,indexing='ij'); R=np.sqrt(1-z*z); p=np.stack([R*np.cos(P),R*np.sin(P),z]).reshape(3,-1)
    e1=np.stack([-np.sin(P),np.cos(P),0*P]).reshape(3,-1); f=Fam(pts=(p,e1,np.cross(p,e1,axis=0),np.full(n*m,4*np.pi/(n*m))))
    for s,nm in ((0,'0'),(.5,'h'),(2,'2')):
        M,g,_=f.dens(f.jets(f.coef(NEW,np.array([s])),NEW[7])); d=(M*M/(4*g**2.5))[0]; print(s,d.sum()*4/(n*m),d.max())
        png(f'dens{nm}.png',ramp(d.reshape(n,m)/20,['FFFFFF','CCE3FD','84B9F3','338CED','1757AC','0A2A58']))
    q=np.load('ab.npz'); M=q['M'].T[::-1]; o=np.where((M<=16.0000001)[...,None],hx('338CED'),255-np.minimum(70,12+(np.maximum(M-16,0)*15))[...,None]*np.ones(3)); png('ab.png',np.repeat(np.repeat(o.astype(np.uint8),6,0),6,1))
