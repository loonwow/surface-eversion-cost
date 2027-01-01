# Energy W/pi of the simpler path, ordinary floating point. python3 path.py t1 t2 ...
import sys, numpy as np
H = 3/16
def surf(z, t, h=H):
    a = np.abs(z)**2; X, Y, Z = 2*z.real/(1+a), 2*z.imag/(1+a), (1-a)/(1+a); w = X + 1j*Y; r = X*X + Y*Y
    D = z**4 + 2*3**.5*z**2 - 1
    # numerators times conj(D), so that zeros of D do no harm
    N = [1j*(z**3-z), z**3+z, .5j*(z**4+1)]; d2 = abs(D)**2
    A = [(n*D.conj()).real for n in N]; A[2] = A[2] + h*d2
    # |X0 + h e3|^2 |D|^2 = |Re(N conj D)/|D| + h|D| e3|^2, written without dividing by D
    Ds = z**4 - 2*3**.5*z**2 - 1
    C = .5*sum(abs(n)**2 for n in N) - (Ds*D.conj()).real/8 + 2*h*(N[2]*D.conj()).real + h*h*d2
    c = (7-5*r)*w.conj() + w**3/3 + 0j
    q = -3j*w.conj()*Z; s = 1j*w.conj(); k = (1+t*t)**-1.5
    return np.array([A[0]/C + t*c.real + t*t*q.real + t**3*s.real, A[1]/C + t*c.imag + t*t*q.imag + t**3*s.imag,
                     A[2]/C + t*(4*Z - 4*X*Y/3) - 5*t*t*r - t**3*Z])*k
def energy(t, n=60, m=120, e=2e-3):
    x, wx = np.polynomial.legendre.leggauss(n); T = 0.
    ph = (np.arange(m)+.5)*2*np.pi/m
    th, P = np.meshgrid(np.arccos(x), ph, indexing='ij')
    f = lambda i, j: surf(np.tan((th+i*e)/2)*np.exp(1j*(P+j*e/np.sin(th))), t)
    F = {(i, j): f(i, j) for i in (-2,-1,0,1,2) for j in (-2,-1,0,1,2)}
    c1 = {-2:1/12,-1:-2/3,1:2/3,2:-1/12}; c2 = {-2:-1/12,-1:4/3,0:-5/2,1:4/3,2:-1/12}
    a = sum(v*F[i,0] for i, v in c1.items())/e; b = sum(v*F[0,i] for i, v in c1.items())/e
    aa = sum(v*F[i,0] for i, v in c2.items())/e**2; bb = sum(v*F[0,i] for i, v in c2.items())/e**2
    ab = sum(u*v*F[i,j] for i, u in c1.items() for j, v in c1.items())/e**2
    N = np.cross(a, b, axis=0); g = (N*N).sum(0); d = lambda p, q: (p*q).sum(0)
    M = d(a,a)*d(bb,N) - 2*d(a,b)*d(ab,N) + d(b,b)*d(aa,N)
    return float((M*M/(4*g**2.5)*wx[:,None]).sum()*2*np.pi/m/np.pi)
if __name__ == '__main__':
    for t in map(float, sys.argv[1:] or ['0','.5','1','2','5']): print(t, round(energy(t), 4))
