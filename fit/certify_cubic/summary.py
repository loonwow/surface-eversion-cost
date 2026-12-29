"""Rechecks the saved pieces: coverage of [0,1], every piece certified, and the exact symmetry of the coefficients."""
import json, os, numpy as np, geom
HERE=os.path.dirname(os.path.abspath(__file__))
R=sorted((json.loads(l) for l in open(HERE+"/out/pieces.jsonl")),key=lambda r:(r["a"],r["b"]))
at=0.
for r in R:
    assert r["a"]<=at, ("gap",at,r["a"]); at=max(at,r["b"])
assert at==1. and R[0]["start"] and all(r["ok"] and r["dmax"]<0 for r in R)
# symmetry: f(sigma p) rotated back, on the monomial coefficients, must give -C1, +C2, -C3 exactly
rng=np.random.default_rng(1); P=rng.normal(size=(4000,3)); P/=np.linalg.norm(P,axis=1)[:,None]
M=lambda p:np.stack([p[:,0]**i*p[:,1]**j*p[:,2]**k for i,j,k in geom.MON],1)
S=np.linalg.lstsq(M(P),M(np.stack([-P[:,1],P[:,0],-P[:,2]],1)),rcond=None)[0]; assert abs(S-np.rint(S)).max()<1e-8; S=np.rint(S)
Rm=np.array([[0,-1,0],[1,0,0],[0,0,1.]])
for c,p in zip(np.load(HERE+"/cubic.npz")["C"],(-1,1,-1)): assert np.array_equal((S@c)@Rm,p*c) and np.array_equal(c*geom.MASK,c)
print(f"pieces {len(R)}: s in [0,1] covered, all immersions, dW/ds < 0 everywhere for s>0")
print("highest upper bound on any piece away from the start:",max(r["upper"] for r in R if not r["start"]),"pi")
print("energy at s=1 at most",R[-1]["end"],"pi (8pi needed)")
