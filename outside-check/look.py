"""ordinary floating point on the new numbers: energies, W' and where it is flattest"""
from numerics import *
x,y,Wt=disc(80,260); S=pieces(x,y,k,np.ones_like(x))
def W(u,v): a,b=D(S,Wt,u,v),D(S,Wt,u,-v); return a[0]+b[0],min(a[1],b[1])
for s in (0,.02,.05,.1,124000/2**20,.12,.2,.3,.4,.5,.57,.6,.7,.8,.9,1): print("P(1,%.4f) W/pi=%.9f min g %.3g"%((s,)+W(1,s)))
for s in (.8,.5,.3,.1,0): print("P(%g,1) W/pi=%.9f min g %.3g"%((s,)+W(s,1)))
h=1e-4; d=lambda f,s:(f(s+h)-f(s-h))/(2*h)
A=[(s,d(lambda q:W(1,q)[0],s)) for s in np.linspace(1/64,1,127)]; B=[(s,d(lambda q:W(q,1)[0],s)) for s in np.linspace(1/64,1,127)]
print("largest W'/pi on P(1,s):",max(A,key=lambda t:t[1])," values:",[(round(s,3),round(w,3)) for s,w in A[::6]])
print("smallest dW/dt/pi on P(t,1):",min(B,key=lambda t:t[1])," values:",[(round(s,3),round(w,3)) for s,w in B[::6]])
h=.02; w0=W(1,0)[0]; print("W''(0)/2pi about",(W(1,h)[0]-w0)/h**2," round end t^2 coefficient",(W(h,1)[0]-4)/h**2)
