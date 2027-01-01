import numpy as np
pi=np.pi
# the landscape figure is drawn by relief.py (land3d.png, landpath.dat, ridge.dat, block.dat) and png.py (top.png)
C=np.loadtxt('curve.txt'); t,s,w,c,A=C.T
def wr(n,rows): open(n,'w').write('\n'.join(' '.join(f'{v:.6g}' for v in r) for r in rows)+'\n')
wr('flip.dat',[(-1,4)]+[(-a,b) for a,b in list(zip(t,w))[:0:-1]]+[(a,b) for a,b in zip(t,w)]+[(1,4)])
# loop: angle 2 arctan s
ph=2*np.arctan(s); wr('loop.dat',[(np.cos(p),np.sin(p),v) for p,v in zip(ph,w)]+[(-1,0,4)]+[(np.cos(p),-np.sin(p),v) for p,v in list(zip(ph,w))[::-1]])
wr('room.dat',[(a,16-b) for a,b in zip(s,w) if a>0 and a<60]); g5=np.loadtxt('sig.txt'); wr('crease.dat',[(a,b) for a,_,b in g5]+[(1,1)])
D=np.load('dens.npy')
for k,nm in ((0,'0'),(1,'h'),(3,'2')):
    d=D[k].reshape(20,2,40,2).mean((1,3))
    with open(f'dens{nm}.dat','w') as f:
        for i in range(20):
            for j in range(40): f.write(f'{(j+.5)*9:.4g} {(i+.5)/10-1:.4g} {d[i,j]:.4g}\n')
            f.write('\n')
    print(nm,d.max(),d.mean()*4)
q=np.load('ab.npz'); A_,B,M=q['A'],q['B'],q['M']
with open('ab.dat','w') as f:
    for j in range(len(B)):
        for i in range(len(A_)):
            v=M[i,j]; f.write(f'{A_[i]:.4f} {B[j]:.4f} {0 if v<=16.0000001 else min(1,.0+ (v-16)/ 4+.15):.3f}\n')
        f.write('\n')
