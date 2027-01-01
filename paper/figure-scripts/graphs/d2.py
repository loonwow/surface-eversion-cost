import numpy as np
from fast import *
NEW=np.array([7,5,1/3,4,2/3,3,5,3/16,1]); pi=np.pi
g=Fam(40,40)
# (a,b) map: highest energy over s>0
A=np.linspace(4,10,97); B=np.linspace(2.5,7.5,81); ss=np.r_[.01,.03,np.linspace(.06,2.4,36)]
M=np.zeros((97,81)); K=np.zeros((97,81)); S=ss[None]
for i,a in enumerate(A):
    P=np.repeat(NEW[None],81,0); P[:,0]=a; P[:,1]=B
    for j in range(81):
        w,c=g.W(P[j],ss,True); M[i,j]=w.max(); K[i,j]=c.min()
np.savez('ab.npz',A=A,B=B,M=M,K=K)
ok=(M<16.0000001); print('share under 16:',ok.mean()); 
for j in range(0): print('%.2f '%B[j]+''.join('#' if M[i,j]<=16.0000001 else ('+' if M[i,j]<16.05 else '.') for i in range(49)))
