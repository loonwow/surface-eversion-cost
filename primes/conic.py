"""Why mod p sees extra four-sheet points: the real axis z=t maps onto a conic, 4 to 1 over complex t, only 2 to 1 over real t."""
import numpy as np
S=3**.5
D=np.array([1,0,2*S,0,-1],complex)[::-1]           # coefficients, highest power first
P=[np.array([1j,0,-1j,0]), np.array([1,0,1,0],complex), np.array([0.5j,0,0,0,0.5j])+D/2]
def Psi(t):
    # for real t the real part is taken coefficient by coefficient, so the formula continues to complex t
    Dv=np.polyval(D,t); V=np.array([(np.polyval(p,t)*np.polyval(D.conj(),t)+np.polyval(p.conj(),t)*Dv)/2 for p in P])
    return V/(Dv*np.polyval(D.conj(),t))
def Psi_point(t): v=Psi(t); return v/(v*v).sum()
def poly_parts():
    A=[(np.polymul(p,D.conj())+np.polymul(p.conj(),D))/2 for p in P]; N=np.polymul(D,D.conj())
    S2=sum_=A[0]*0
    s=np.zeros(1,complex)
    for a in A: s=np.polyadd(s,np.polymul(a,a))
    C=np.polydiv(s,N)[0]                               # |A|^2 = |D|^2 * C
    return A,C
A,C=poly_parts()
for t0 in (0.3,0.8,2.0):
    q=Psi_point(t0+0j)
    k=int(np.argmax(np.abs(q[1:])))+1
    r=np.roots(np.polysub(A[k],q[k]*C)); j=3-k
    good=[t for t in r if abs(np.polyval(A[j],t)/np.polyval(C,t)-q[j])<1e-7]
    print("point",np.round(q.real,4),"preimages t:",np.round(np.sort_complex(np.array(good)),4))
