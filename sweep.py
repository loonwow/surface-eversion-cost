"""Second-round check: same experiment as flow.py, with tighter relaxation of the halfway shape
and a smaller nudge. usage: sweep.py L push stage1_stop   (one side only; the other is its mirror image)"""
import sys, time, numpy as np, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flow import *
L = int(sys.argv[1]); push = float(sys.argv[2]); stop1 = float(sys.argv[3]); nt, nf = 2*L+8, 4*(L+4); t0 = time.time()
g = Grid(L, nt, nf); fine = Grid(L, 4*L, 8*L)
wq = (g.w*np.sin(g.th))[:,None]; fit = lambda X: g.B[0].T@(wq*X)
idx = np.arange(nt*nf).reshape(nt, nf); sig = np.roll(idx[::-1], -nf//4, axis=1).ravel()
R = np.array([[0.,-1,0],[1,0,0],[0,0,1]])
def sym(c):
    out = 0; X = g.B[0]@c
    for _ in range(4): out = out + X; X = X[sig]@R
    return fit(out/4)
c = fit(morin(g.th, g.ph)); pre = (1/(1.+(g.deg*(g.deg+1.))**2))[:,None]
c, h0 = lbfgs(g, sym(c), pre, 1500, 10**6, proj=sym, stop=stop1)
half = energy(g,c,False)/np.pi; halff = energy(fine,c,False)/np.pi
c1 = c + push*fit(normals(g, c)); frames = [(energy(g,c,False), c), (energy(g,c1,False), c1)]
start = frames[1][0]/np.pi
c1, h1 = lbfgs(g, c1, pre, 600, 10**6, stop=14.5, frames=frames, check=True)
c2, h2 = lbfgs(g, c1, pre, 2500, 10**6, lam=1.0, stop=7.5, frames=frames, check=True)
frames.append((h2[-1], c2)); hist = np.array(h1+h2)/np.pi
fmax = max(energy(fine,x,False) for _,x in frames)/np.pi
print(f"RESULT L={L} push={push} stage1 steps {len(h0)} halfway W/pi {half:.6f} (fine grid {halff:.6f}) after nudge {start:.6f} peak over all steps {max(start,hist.max()):.6f} fine-grid peak of saved shapes {fmax:.6f} end {hist[-1]:.4f} min area density {min(info(fine,x)['minJ'] for _,x in frames):.4f} time {time.time()-t0:.0f}s", flush=True)
np.savez(f"/tmp/sweep{L}_{push}.npz", W=np.array([e for e,_ in frames]), c=np.array([x for _,x in frames]), hist=hist)
