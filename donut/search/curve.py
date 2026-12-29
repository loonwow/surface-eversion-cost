import sys; sys.dont_write_bytecode=True
sys.path[:0]=['/tmp/w']
import numpy as np, json
from fast import *
d=np.load('flip_path.npz'); C=d['c']; W=d['W']; M=28
S=np.empty((477,)+C.shape[1:]); S[::2]=C; S[1::2]=(C[1:]+C[:-1])/2
# which grid gave W? recompute a spread of shapes on a finer one
f=G(M,300,.004); idx=[0,60,120,182,236,300,350,420,476]
for i in idx: print(i, round(W[i],4), round(f.W(S[i])/np.pi,4))
# size-of-change x: L2 distance after removing rigid motion and scale
n=80; x=2*np.pi*np.arange(n)/n; B=b1(M,x)[0]
P=np.einsum('ka,siab,lb->skli',B,S,B).reshape(477,-1,3); P-=P.mean(1,keepdims=True); P/=np.sqrt((P**2).sum((1,2),keepdims=True))
s=[0.]
for a,b in zip(P[:-1],P[1:]):
    U,D,V=np.linalg.svd(a.T@b); D[-1]*=np.sign(np.linalg.det(U@V)); s.append(s[-1]+np.sqrt(max(0,2-2*D.sum())))
s=np.array(s)/s[-1]
print('x at peak',s[182],'low',s[182+W[182:].argmin()],W[182:].min())
pts=[[0,round(float(W[0]),2)]]
for a,w in zip(s,W):
    if a-pts[-1][0]>=.004 or abs(w-pts[-1][1])>=.12: pts.append([round(float(a),4),round(float(w),2)])
i=182; pts.append([round(float(s[i]),4),16.0]); pts.append([1,round(float(W[-1]),2)]); pts.sort()
json.dump(pts,open('curve.json','w'),separators=(',',':')); print(len(pts),json.dumps(pts,separators=(',',':')))
