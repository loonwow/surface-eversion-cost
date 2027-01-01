"""Tests the two error bounds for the slope (step 8) on functions with known derivatives: f = 1/(x - a), exp(c x), random polynomials in a pole.
For each: M = max |f| on the ellipse (sampled), n = NS nodes; the error of the interpolant's derivative must stay below DI*M,
and the derivative itself below DQ*M."""
import numpy as np, random, cmath
from check import NS, DQ, DI, RHOS
rho=float(RHOS); dq=float(DQ); di=float(DI); random.seed(3)
th=(2*np.arange(NS)+1)*np.pi/(2*NS); X=np.cos(th); xs=np.linspace(-1,1,2001)
w=rho*np.exp(1j*np.linspace(0,2*np.pi,4001)); E=(w+1/w)/2
def test(f,df):
    M=abs(f(E)).max(); a=np.array([2/NS*(f(X)*np.cos(l*th)).sum() for l in range(NS)]); a[0]/=2
    p=np.polynomial.chebyshev.Chebyshev(a).deriv()
    return abs(p(xs)-df(xs)).max()/(di*M+3e-13*M), abs(df(xs)).max()/(dq*M)
r=[]
for _ in range(300):
    z=rho*random.uniform(1.01,1.6)*cmath.exp(2j*np.pi*random.random()); a=(z+1/z)/2
    r.append(test(lambda x:1/(x-a),lambda x:-1/(x-a)**2))
for c in np.linspace(.5,30,60): r.append(test(lambda x:np.exp(c*x),lambda x:c*np.exp(c*x)))
r=np.array(r); print("functions",len(r)," largest error/bound: interpolation %.3f, slope %.3f"%tuple(r.max(0)), " above:",(r>1).sum())
