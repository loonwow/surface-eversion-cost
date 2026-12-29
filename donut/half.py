"""Donut flip from a symmetric halfway donut (same recipe as the sphere run). Numerical, NOT a proof.
Halfway shape: f(u,v) = N(u) + r cos v T(u) + r sin v (cos ku B - sin ku N(u)), round circles of radius r lying in
planes that CONTAIN the core's tangent and turn k times around it. It satisfies f(-u, v+pi) = Rx f(u,v)
(Rx = half turn about the x-axis), and (-u, v+pi) reverses the donut's orientation, so the half turn swaps its sides.
usage: half.py k r [M]"""
import sys, os, time, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from torus import *
k = int(sys.argv[1]); r = float(sys.argv[2]); M = int(sys.argv[3]) if len(sys.argv) > 3 else 10; t0 = time.time()
nu = nv = 8*M+8
g = TGrid(M, nu, nv); fine = TGrid(M, 2*nu, 2*nv); tag = f"k{k}_r{r}_M{M}_lam{os.environ.get('LAM',1.0)}"
N, T, B = frame(g.u)
X0 = N + r*np.cos(g.v)[:,None]*T + r*np.sin(g.v)[:,None]*(np.cos(k*g.u)[:,None]*B - np.sin(k*g.u)[:,None]*N)
idx = np.arange(nu*nv).reshape(nu, nv); sig = np.roll(idx[(-np.arange(nu)) % nu], -nv//2, axis=1).ravel()
Rx = np.diag([1., -1., -1.])
print("symmetry error of formula", np.abs(X0[sig] - X0@Rx).max(), flush=True)
def sym(c):
    X = g.B[0]@c; return g.fit((X + X[sig]@Rx)/2)
c = g.fit(X0); pre = (1/(1.+(g.deg*(g.deg+1))**2))[:,None]; LAM = float(os.environ.get('LAM', 1.0))
i0 = tinfo(fine, c); print(f"{tag}: formula halfway W/pi {energy(fine,c,False)/np.pi:.3f} min density {i0['minJ']:.4f} total curvature/pi {i0['totalK']:.2e}", flush=True)
c, h0 = lbfgs(g, sym(c), pre, int(os.environ.get('S1', 1500)), 10**6, proj=sym, stop=0, lam=LAM)
i1 = tinfo(fine, c); Wh = energy(g,c,False)/np.pi
print(f"settled halfway ({len(h0)} steps): W/pi {Wh:.5f} fine {energy(fine,c,False)/np.pi:.5f} min density {i1['minJ']:.4f} total curvature/pi {i1['totalK']:.2e} last drops {[round(float(x),5) for x in np.diff(h0[-4:])/np.pi]}  {time.time()-t0:.0f}s", flush=True)
np.save(f"/tmp/dhalf_{tag}.npy", c)
for sgn in (+1, -1):
    c1 = c + sgn*float(os.environ.get('PUSH', 0.01))*g.fit(normals(g, c)); frames = [(energy(g,c,False), c), (energy(g,c1,False), c1)]
    c2, h = lbfgs(g, c1, pre, int(os.environ.get('S2', 3000)), 10**6, stop=float(os.environ.get('STOP', 6.6)), frames=frames, check=True, lam=LAM)
    frames.append((h[-1], c2)); hist = np.array([frames[1][0]] + h)/np.pi; i2 = tinfo(fine, c2)
    print(f"RESULT {tag} side {sgn:+d}: after nudge {hist[0]:.5f} peak {hist.max():.5f} end W/pi {hist[-1]:.4f} (fine {energy(fine,c2,False)/np.pi:.4f}) steps {len(h)} end volume {i2['vol']:+.3f} end min density {i2['minJ']:.4f} path min density {min(tinfo(fine,x)['minJ'] for _,x in frames):.4f} fine peak {max(energy(fine,x,False) for _,x in frames)/np.pi:.5f} {time.time()-t0:.0f}s", flush=True)
    np.savez(f"/tmp/dpath_{tag}{sgn:+d}.npz", W=np.array([e for e,_ in frames]), c=np.array([x for _,x in frames]), hist=hist)
