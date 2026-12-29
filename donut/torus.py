"""Donut (torus) tools. Numerical experiment, NOT a proof.
Explicit flip: round circles of radius r centred on a core circle of radius 1; the plane of the circle at
core angle u has unit normal  nu = cos(pi s) T + sin(pi s)(cos u N + sin u B),  s from 0 (standard donut)
to 1 (same donut, circles traversed the other way = inside out)."""
import numpy as np, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))+"/..")
from flow import energy, lbfgs, normals

class TGrid:
    """Real Fourier basis on the torus, modes |m|,|n| <= M, uniform grid nu x nv. Same interface as flow.Grid."""
    def __init__(s, M, nu, nv):
        u = 2*np.pi*np.arange(nu)/nu; v = 2*np.pi*np.arange(nv)/nv
        s.u = np.repeat(u, nv); s.v = np.tile(v, nu); s.nu, s.nv, s.M = nu, nv, M
        s.w = np.full(nu*nv, (2*np.pi/nu)*(2*np.pi/nv)); s.th = np.full(nu*nv, np.pi/2)
        B = [[] for _ in range(6)]; deg = []
        for m in range(0, M+1):
            for n in range(-M, M+1):
                if m == 0 and n < 0: continue
                ph = m*s.u + n*s.v; k = 1/(2*np.pi) if (m == 0 and n == 0) else 1/(np.sqrt(2)*np.pi)
                for fn, d1, d2 in ((np.cos(ph), -np.sin(ph), -np.cos(ph)), (np.sin(ph), np.cos(ph), -np.sin(ph))):
                    if m == 0 and n == 0 and fn is not None and d1.any() == False and len(deg) and deg[-1] == 0: continue
                    for i, x in enumerate((fn, m*d1, n*d1, m*m*d2, m*n*d2, n*n*d2)): B[i].append(k*x)
                    deg.append(m*m+n*n)
        keep = [i for i in range(len(deg)) if np.abs(B[0][i]).max() > 1e-12]
        s.B = [np.array([b[i] for i in keep]).T.copy() for b in B]; d2 = np.array([deg[i] for i in keep], float); s.deg = (-1+np.sqrt(1+4*d2))/2   # so that deg*(deg+1) = m^2+n^2, as flow.total expects
    def fit(s, X): return s.B[0].T@(s.w[:,None]*X)

def frame(u):
    z = np.zeros_like(u); o = np.ones_like(u)
    return np.stack([np.cos(u), np.sin(u), z], 1), np.stack([-np.sin(u), np.cos(u), z], 1), np.stack([z, z, o], 1)  # N, T, B

def explicit(u, v, s, r, k=1):
    N, T, B = frame(u); a = np.sin(k*u)[:,None]*N - np.cos(k*u)[:,None]*B; th = np.pi*s
    rot = lambda x: x*np.cos(th) + np.cross(a, x)*np.sin(th) + a*(a*x).sum(1)[:,None]*(1-np.cos(th))
    return N + r*(np.cos(v)[:,None]*rot(N) + np.sin(v)[:,None]*rot(B))

def halfway(u, v, r):
    """s = 1/2 with the frame (T, nu x T): satisfies f(-u, v+pi) = Rx f(u, v), Rx = half turn about the x-axis."""
    N, T, B = frame(u)
    return N + r*np.cos(v)[:,None]*T + r*np.sin(v)[:,None]*(np.cos(u)[:,None]*B - np.sin(u)[:,None]*N)

def tinfo(g, c):
    f, fu, fv, fuu, fuv, fvv = [b@c for b in g.B]
    Nn = np.cross(fu, fv); J = np.linalg.norm(Nn, axis=1); n = Nn/J[:,None]; A = np.sum(g.w*J)
    E=(fu*fu).sum(1); F=(fu*fv).sum(1); G=(fv*fv).sum(1)
    K = ((fuu*n).sum(1)*(fvv*n).sum(1) - (fuv*n).sum(1)**2)/(J*J)
    cen = (g.w*J)@f/A; V = np.sum(g.w*J*((f-cen)*n).sum(1))/3
    return dict(minJ=J.min()/J.mean(), vol=V/A**1.5*6*np.sqrt(np.pi), totalK=np.sum(g.w*J*K)/np.pi, area=A)

if __name__ == "__main__":
    M = 10; g = TGrid(M, 64, 64); fine = TGrid(M, 128, 128)
    print("basis size", g.B[0].shape, "orthonormal error", np.abs(g.B[0].T@(g.w[:,None]*g.B[0]) - np.eye(g.B[0].shape[1])).max())
    for r in (0.3, 0.45, 0.6, 0.75):
        out = []
        for s in np.linspace(0, 1, 21):
            X = explicit(fine.u, fine.v, s, r); c = fine.fit(X); err = np.abs(fine.B[0]@c - X).max()
            i = tinfo(fine, c); out.append((s, energy(fine, c, False)/np.pi, i["minJ"], err, i["vol"], i["totalK"]))
        print(f"r={r}: W/pi along explicit flip:", " ".join(f"{o[1]:.2f}" for o in out))
        print(f"      min area density {min(o[2] for o in out):.4f} at s={min(out,key=lambda o:o[2])[0]:.2f}; max fit error {max(o[3] for o in out):.1e}; volume sign start {out[0][4]:+.3f} end {out[-1][4]:+.3f}; total curvature/pi {max(abs(o[5]) for o in out):.3f}")
