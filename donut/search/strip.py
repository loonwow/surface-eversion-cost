import sys; sys.path[:0]=['donut']; sys.dont_write_bytecode=True
from trender import draw; from fast import *; from PIL import Image,ImageDraw,ImageFont
d=np.load('flip_path.npz'); C=d['c']; M=28; n=110; x=2*np.pi*np.arange(n)/n; B=b1(M,x)[0]; f=G(M,200,.004); W=np.array([f.W(c)/np.pi for c in C]); pk=W.argmax()
def near(lo,hi,w): r=np.arange(lo,hi); return r[np.argmin(abs(W[lo:hi]-w))]
low=pk+np.argmin(W[pk:]); ids=[0,near(0,pk,10.),near(0,pk,14.),pk,near(pk,low,13.),low,len(C)-1]; print(ids,W[ids].round(2))
ax=np.linalg.eigh((d['R']+d['R'].T)/2)[1][:,2]; ims=[]
for cut in(None,0.):
    for i in ids: ims.append(draw(np.einsum('ka,iab,lb->kli',B,C[i],B),az=30,el=25,cut=cut,size=300))
im=Image.new('RGB',(300*len(ids),660),'white'); D=ImageDraw.Draw(im); F=ImageFont.truetype('/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf',18)
for q,x in enumerate(ims): im.paste(x,(300*(q%len(ids)),30+300*(q//len(ids))))
for q,i in enumerate(ids): D.text((300*q+10,5),['ordinary donut','','','halfway shape','','lowest on this side','figure-eight donut'][q]+f'  {W[i]:.1f}\u03c0',fill='black',font=F)
im.save('flip.png')
