"""Taylor expansion of the bending energy at the halfway shape: slope (gradient) and bend (Hessian).
usage: hess.py L   -- needs sweep{L}_0.001.npz copied to /tmp (it is in this folder) (frame 0 = relaxed halfway shape). Numerical, not a proof."""
import sys, os, time, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flow import *
L = int(sys.argv[1]); nt, nf = 2*L+8, 4*(L+4); g = Grid(L, nt, nf); fine = Grid(L, 4*L, 8*L); t0 = time.time()
c = np.load(f"/tmp/sweep{L}_0.001.npz")["c"][0]; n = c.size
S = np.sqrt(1/(1.+(g.deg*(g.deg+1.))**2))[:,None]*np.ones((1,3))          # scaling: compare directions fairly
W0, G = energy(g, c); gy = (S*G).ravel()
A = float(np.sum((g.w*np.linalg.norm(np.cross(g.B[1]@c, g.B[2]@c),axis=1)))); R0 = np.sqrt(A/4/np.pi)
print(f"L={L} W/pi {W0/np.pi:.7f}  slope size |grad| (scaled) {np.linalg.norm(gy):.2e}  size of surface R={R0:.3f}")
H = np.zeros((n, n)); h = 2e-4*R0
for j in range(n):
    e = np.zeros(n); e[j] = h; d = S*e.reshape(c.shape)
    H[:, j] = ((S*energy(g, c+d)[1]) - (S*energy(g, c-d)[1])).ravel()/(2*h)
print("asymmetry of Hessian", np.abs(H-H.T).max(), "scale", np.abs(H).max()); H = (H+H.T)/2
ev, V = np.linalg.eigh(H); ev = ev*R0*R0
print("lowest 6 bends:", np.round(ev[:6], 5)); print("count below -1e-3:", (ev < -1e-3).sum(), " between -1e-3 and 1e-3:", (abs(ev) < 1e-3).sum(), " above:", (ev > 1e-3).sum())
v = (S*V[:, 0].reshape(c.shape)); np.save(f"/tmp/neg{L}.npy", v)
# is the downhill direction odd under the 4-fold symmetry (so the two sides are mirror images)?
idx = np.arange(nt*nf).reshape(nt, nf); sig = np.roll(idx[::-1], -nf//4, axis=1).ravel(); Rm = np.array([[0.,-1,0],[1,0,0],[0,0,1]])
X = g.B[0]@v; print("symmetry of downhill direction: |v∘σ - Rv| =", np.abs(X[sig]-X@Rm.T).max(), " |v∘σ + Rv| =", np.abs(X[sig]+X@Rm.T).max(), " size", np.abs(X).max())
print("Taylor check along downhill direction (fine grid): t, (W(t)-W0)/pi, predicted bend term")
for t in (-0.04,-0.02,-0.01,0.01,0.02,0.04):
    print(f"   {t:+.2f}  {(energy(fine,c+t*R0*v,False)-energy(fine,c,False))/np.pi:+.3e}  {0.5*ev[0]*t*t/np.pi:+.3e}")
print(f"{time.time()-t0:.0f}s", flush=True)
if len(sys.argv) > 2:      # descend from both sides, starting along the downhill direction
    pre = (1/(1.+(g.deg*(g.deg+1.))**2))[:,None]
    for sgn in (+1, -1):
        c1 = c + sgn*0.02*R0*v; frames = [(energy(g,c,False), c), (energy(g,c1,False), c1)]
        c1, h1 = lbfgs(g, c1, pre, 600, 10**6, stop=14.5, frames=frames, check=True)
        c2, h2 = lbfgs(g, c1, pre, 2500, 10**6, lam=1.0, stop=7.5, frames=frames, check=True)
        frames.append((h2[-1], c2)); hist = np.array([frames[1][0]/np.pi*np.pi]+h1+h2)/np.pi
        r = info(fine, c2)
        print(f"RESULT side {sgn:+d}: start W/pi {frames[1][0]/np.pi:.6f}, peak after leaving halfway {hist.max():.6f}, fine-grid peak of saved shapes (incl. halfway) {max(energy(fine,x,False) for _,x in frames)/np.pi:.6f}, end {hist[-1]:.4f}, volume sign {r['vol']:+.3f}, min area density {min(info(fine,x)['minJ'] for _,x in frames):.4f}, {time.time()-t0:.0f}s", flush=True)
        np.savez(f"/tmp/taylor{L}{sgn:+d}.npz", W=np.array([e for e,_ in frames]), c=np.array([x for _,x in frames]), hist=hist)
