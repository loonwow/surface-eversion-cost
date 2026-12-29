"""Choose the straight pieces (floating point only): node 1 lies along the true downhill direction, then greedy long pieces. Writes nodes.npz."""
import sys, os, numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE,os.path.join(HERE,"..")]
import geom
Z=np.load("/tmp/t/path5.npz"); C=geom.harm_to_mono(5); c=np.array([C@x for x in Z["c"]])*geom.MASK; x=C@Z["x"]*geom.MASK; G=geom.FloatGrid(44)
for T in (1,2,3,4,5,6,8): print("ray",T,G.W(T*x))
T=float(sys.argv[1]); S=T*x; nodes=[0*x,S]; cur=S; i=0
def seg(a,b_,cap):
    m=max(G.W((1-t)*a+t*b_)[0] for t in np.linspace(0,1,9)); j=min(G.W((1-t)*a+t*b_)[1] for t in np.linspace(0,1,9)); return m<cap and j>.012
while i<len(c)-1:
    w0=G.W(cur)[0]; best=None
    for j in range(len(c)-1,i,-6):
        if seg(cur,c[j],(w0+.02 if w0>15.5 else w0+.3)): best=j; break
    if best is None: print("stuck",i,w0); break
    i=best; cur=c[i]; nodes.append(cur); print(i,G.W(cur),flush=True)
    if G.W(cur)[0]<7.95: break
np.savez(HERE+"/nodes.npz",c=np.array(nodes))
for k in range(len(nodes)-1): print("leg",k,[f"{a:.3f}/{b_:.3f}" for a,b_ in (G.W((1-t)*nodes[k]+t*nodes[k+1]) for t in np.linspace(0,1,9))])
