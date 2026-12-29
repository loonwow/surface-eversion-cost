# The owner's question: how much space is sealed off from the outside? Voxel flood fill, surfaces scaled to area 4pi (round sphere of radius 1 has 4.18879).
import vol, sys, numpy as np
from vol import *
def trapped(c,n):
    _,_,A=surf(c); k=np.sqrt(4*np.pi/A)
    th=(np.arange(1400)+.5)*np.pi/1400; ph=(np.arange(2800)+.5)*2*np.pi/2800; T,P=np.meshgrid(th,ph,indexing='ij')
    f=trap.f(np.arctanh(np.cos(T)),P,c)*k; lo=f.reshape(3,-1).min(1); hi=f.reshape(3,-1).max(1); h=(hi-lo).max()/n
    g=np.zeros((n+5,)*3,bool)
    def mark(q): i=((q.reshape(3,-1)-lo[:,None])/h).astype(int)+2; g[i[0],i[1],i[2]]=1
    mark(f); mark((f[:,1:]+f[:,:-1])/2); mark((f+np.roll(f,1,2))/2)
    gap=max(np.sqrt(((f[:,1:]-f[:,:-1])**2).sum(0)).max(),np.sqrt(((f-np.roll(f,1,2))**2).sum(0)).max())/h
    out=np.zeros_like(g); out[0]=1; free=~g
    while 1:
        b=out.sum()
        for _ in range(12):
            for ax in range(3):
                o=np.moveaxis(out,ax,0); fr=np.moveaxis(free,ax,0)
                o[1:]|=o[:-1]&fr[1:]; o[:-1]|=o[1:]&fr[:-1]
        if out.sum()==b: break
    inside=(~out&free).sum()*h**3; wall=g.sum()*h**3; return inside+wall/2,wall/2,gap
V0=4*np.pi/3
for s in (0,.05,.1,.2,.3,.4,.5,.7,1):
    v,e,gap=trapped(cs(s),220); print('s %.2f sealed space %.3f of the round sphere (+-%.3f), sample gap %.2f voxel'%(s,v/V0,e/V0,gap),flush=True)
