"""Draw donut shapes (blue = one side, orange = the other). usage: trender.py M out.png file.npy[:frame] ... [--view az,el]"""
import numpy as np, sys, os
from PIL import Image
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from torus import TGrid
def draw(P, az=35, el=28, size=330, ss=2, cut=None):
    P = np.concatenate([P, P[:, :1]], 1); P = np.concatenate([P, P[:1]], 0); P = P - P.reshape(-1,3).mean(0)
    a, b = np.radians(az), np.radians(el)
    Rz = np.array([[np.cos(a),-np.sin(a),0],[np.sin(a),np.cos(a),0],[0,0,1]]); Rx = np.array([[1,0,0],[0,np.sin(b),np.cos(b)],[0,-np.cos(b),np.sin(b)]])
    P = P@Rz.T@Rx.T; P /= np.abs(P).max()*1.08
    S = size*ss; img = np.full((S,S,3), 255.); zb = np.full((S,S), -9.)
    q = np.stack([P[:-1,:-1], P[1:,:-1], P[1:,1:], P[:-1,1:]], 2).reshape(-1,4,3)
    for tri in ((0,1,2),(0,2,3)):
        for T in q[:, tri]:
            if cut is not None and T[:,2].mean() > cut: continue      # cut away the front to look inside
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
if __name__ == "__main__":
    M = int(sys.argv[1]); out = sys.argv[2]; n = 72; g = TGrid(M, n, n); ims = []
    for a in sys.argv[3:]:
        name, *opt = a.split("@"); f, *fr = name.split(":"); c = np.load(f)
        if f.endswith(".npz"): c = c["c"][int(fr[0])]
        kw = {}
        for o in opt:
            k, v = o.split("="); kw[k] = float(v)
        ims.append(draw((g.B[0]@c).reshape(n, n, 3), **kw))
    im = Image.new("RGB", (330*len(ims), 330), "white")
    for i, x in enumerate(ims): im.paste(x, (330*i, 0))
    im.save(out)
