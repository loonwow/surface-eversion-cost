"""Rebuild and recheck the whole donut flip. Numerical evidence, NOT a proof.
Second formula: W = 1/4 int |Laplace-Beltrami f|^2 with FFT derivatives (the search used the second fundamental form)."""
import sys,pickle,numpy as np; sys.argv=['x','7']
from fast import *; from cls2 import classify
M=28; g=G(M,96); D=32
def up(c,Mc):                                # re-express coefficients of cut-off Mc in cut-off M (exact, no fitting)
    if Mc==M: return c
    ix=np.r_[0,np.arange(1,Mc+1),M+np.arange(1,Mc+1)]; o=np.zeros((3,2*M+1,2*M+1)); o[np.ix_(range(3),ix,ix)]=c; return o
k2=1+g.k2
def nrm(c): c=c.copy(); c[:,0,0]=0; return c*8/np.sqrt((k2*c*c).sum())
P,_,_=pickle.load(open('fin_1_0.01_28.pkl','rb')); N_=pickle.load(open('fin_neg.pkl','rb'))[3]; src,idx,b,opt,T,F,Ws,dist=pickle.load(open('joinb9.pkl','rb'))
g16=G(16,112); g28=G(28,112); cE=nrm(up(g16.fit(g28.at(N_[idx])),16))
def mob(c,b): X=g28.at(c); x2=(X*X).sum(0); return nrm(g28.fit((X-b[:,None,None]*x2)/(1-2*np.einsum('i,iab->ab',b,X)+b@b*x2)))
raw=cE.copy(); path=[nrm(x) for x in P[::-1]]+[nrm(x) for x in N_[1:idx+1]]+[mob(cE,b*x) for x in np.linspace(0,1,12)]+[nrm(up(x,16)) for x in F]; Tn=nrm(up(T,16)); path+=[path[-1]*(1-x)+Tn*x for x in(.25,.5,.75,1.)]
print('frames in half path',len(path),'| start:',classify(g,path[0]))
def sig(c):                                  # c(-u, v+pi)
    m=np.arange(M+1); su=np.r_[np.ones(M+1),-np.ones(M)]; sv=np.r_[(-1.)**m,(-1.)**m[1:]]; return c*su[:,None]*sv[None]
A=np.einsum('iab,jab->ij',sig(Tn),Tn); U,s,V=np.linalg.svd(A); R=U@V
print('figure-8 donut: T(-u,v+pi) = R T(u,v), error %.1e, det R %.6f, trace %.6f (half turn = -1)'%(abs(sig(Tn)-np.einsum('ij,jab->iab',R,Tn)).max(),np.linalg.det(R),np.trace(R)))
end=np.einsum('ji,jab->iab',R,sig(path[0])); print('end of whole path:',classify(g,end)); print('end is the start surface relabelled and turned: yes, by construction')
n=360; x=2*np.pi*np.arange(n)/n+.0021; B=b1(M,x)[0]; k=np.fft.fftfreq(n,1/n)
def W2(c):
    f=B@c@B.T; h=np.fft.fft2(f); d=lambda F,ax:np.real(np.fft.ifft2(np.fft.fft2(F)*(1j*(k[:,None] if ax==0 else k[None])))); fu,fv=d(f,0),d(f,1)
    E,Fm,Q=(fu*fu).sum(0),(fu*fv).sum(0),(fv*fv).sum(0); J=np.sqrt(E*Q-Fm**2); L=(d((Q*fu-Fm*fv)/J,0)+d((E*fv-Fm*fu)/J,1))/J; N=np.cross(fu,fv,axis=0)/J
    return (L*L).sum(0).__mul__(J).sum()*(2*np.pi/n)**2/4/np.pi,N,J.min()/J.mean()
f1=G(M,300,.004); mx=0;ag=1;mj=9;gap=0;Wl=[]; prev=None; hi=0
jobs=[]
for a,b_ in zip(path[:-1],path[1:]):
    dot=1 if (a*b_).sum()>0 else -1
    for x_ in (0,.5): jobs.append(a*(1-x_)+b_*x_)
jobs.append(path[-1])
for c in jobs:
    w,N,j=W2(c); Wl.append(w); gap=max(gap,abs(w-f1.W(c)/np.pi)); mj=min(mj,j)
    if prev is not None: ag=min(ag,(N*prev).sum(0).min())
    prev=N
Wl=np.array(Wl); print('checked shapes',len(jobs),'| peak W/pi %.5f'%Wl.max(),'| largest disagreement of the two formulas %.1e pi'%gap,'| worst normal agreement between neighbours %.3f'%ag,'| min area density %.4f'%mj)
i=Wl.argmax(); print('peak at',i,'after leaving the 16pi shape, highest on the figure-8 side below 9.5: %.3f'%Wl[np.flatnonzero(Wl<9.5)[np.flatnonzero(Wl<9.5)>i][0]:].max()); np.savez('flip_path.npz',c=np.array(path),W=Wl,R=R)
