import sys,time,numpy as np
sys.dont_write_bytecode=True
import symm as s
rng=np.random.default_rng(int(sys.argv[1])); t0=time.time(); best=[]; 
while time.time()-t0<50:
    t=.5+1j*rng.uniform(.3,1.8); eps=[1,-1][rng.integers(2)]; base=1. if eps==1 else 2*t-1; c0=.25*base; y=np.r_[rng.uniform(-.5,.5,2),0.]
    F=lambda y:s.R4(*(lambda q:(q[0],2,q[1]))(s.build(y,t,eps,c0,True)))
    try:
        for it in range(25):
            r,G_=F(y)
            if np.abs(r).max()<1e-12 or abs(y[-1])>.7*t.imag: break
            J=np.array([(F(y+1e-6*e)[0]-F(y-1e-6*e)[0])/2e-6 for e in np.eye(3)]).T
            st=-np.linalg.pinv(J,rcond=1e-6)@r; y=y+st*min(1,.1/np.abs(st).max())
    except Exception: continue
    A,tau,sg=s.build(y,t,eps,c0,True); g11,g12,g22=G_; w=g22/abs(g22); ev=np.linalg.eigvalsh(np.array([[g11/w,g12/w],[g12/w,g22/w]]).real); d=min(abs(A[p]-A[q]+m+n*tau) for p in range(4) for q in range(p) for m in range(-3,4) for n in range(-3,4))
    best.append((np.abs(r).max(),d,ev[0]/ev[1],np.linalg.matrix_rank(J,1e-5),eps,np.round(tau,3),np.round(A[0],3)))
best.sort(key=lambda b:b[0]+(b[1]<.03)); print(len(best)); [print(b) for b in best[:8]]
