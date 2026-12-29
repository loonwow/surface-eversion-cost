"""Draw saved path shapes (blue = original outside, orange = original inside)."""
import numpy as np, sys
from PIL import Image
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flow import Grid
def draw(c, L, g, nt, nf, size=360, ss=2):
    P = (g.B[0]@c); P = P.reshape(nt, nf, 3)
    P = np.concatenate([P, P[:, :1]], 1); P = P - P.reshape(-1,3).mean(0)
    a, b = np.radians(35), np.radians(28)
    Rz = np.array([[np.cos(a),-np.sin(a),0],[np.sin(a),np.cos(a),0],[0,0,1]]); Rx = np.array([[1,0,0],[0,np.sin(b),np.cos(b)],[0,-np.cos(b),np.sin(b)]])
    P = P@Rz.T@Rx.T; P /= np.abs(P).max()*1.08
    S = size*ss; img = np.full((S,S,3), 255.); zb = np.full((S,S), -9.)
    q = np.stack([P[:-1,:-1], P[1:,:-1], P[1:,1:], P[:-1,1:]], 2).reshape(-1,4,3)
    for tri in ((0,1,2),(0,2,3)):
        for T in q[:, tri]:
            n = np.cross(T[1]-T[0], T[2]-T[0]); ln = np.linalg.norm(n)
            if ln < 1e-14: continue
            n /= ln; px = (T[:,0]+1)*S/2; py = (1-T[:,1])*S/2
            x0,x1 = int(max(px.min(),0)), int(min(px.max()+2,S)); y0,y1 = int(max(py.min(),0)), int(min(py.max()+2,S))
            X, Y = np.meshgrid(np.arange(x0,x1)+.5, np.arange(y0,y1)+.5)
            d = (py[1]-py[2])*(px[0]-px[2])+(px[2]-px[1])*(py[0]-py[2])
            if abs(d) < 1e-12: continue
            u = ((py[1]-py[2])*(X-px[2])+(px[2]-px[1])*(Y-py[2]))/d; v = ((py[2]-py[0])*(X-px[2])+(px[0]-px[2])*(Y-py[2]))/d
            z = u*T[0,2]+v*T[1,2]+(1-u-v)*T[2,2]; m = (u>=-1e-6)&(v>=-1e-6)&(u+v<=1+1e-6)&(z>zb[y0:y1,x0:x1])
            base = np.array([70,130,190.]) if n[2] > 0 else np.array([226,130,70.])
            nn = n if n[2] > 0 else -n
            col = base*(.35+.65*max(0, nn@np.array([.35,.45,.82])))+ 40*max(0,nn@np.array([.2,.3,.93]))**20
            img[y0:y1,x0:x1][m] = np.minimum(col,255); zb[y0:y1,x0:x1][m] = z[m]
    return Image.fromarray(img.astype('uint8')).resize((size,size), Image.LANCZOS)
def main(L, out):
    nt, nf = 90, 180; g = Grid(L, nt, nf)
    A = np.load(f"/tmp/path{L}-1.npz"); B = np.load(f"/tmp/path{L}+1.npz"); pi = np.pi
    pick = lambda D, w: D['c'][np.argmin(abs(D['W']/pi-w))]
    # path order: one end -> halfway -> other end
    for i,(D,w) in enumerate([(A,7.5),(A,9.),(A,12.),(A,16.0005),(B,12.),(B,9.),(B,7.5)]):
        draw(pick(D,w), L, g, nt, nf).save(f"{out}/f{i}.png")
if __name__ == "__main__": main(int(sys.argv[1]), sys.argv[2])
