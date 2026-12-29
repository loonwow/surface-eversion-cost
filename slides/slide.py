"""Downhill slides from nudged copies of the 16pi halfway sphere. NUMERICAL EVIDENCE, NOT A PROOF.
usage: slide.py L name [name ...]     name = kind:seed:amp   (results appended to out/L{L}.jsonl)
kinds: low/mid/high = random normal field up to degree 4/8/14; vec = random 3D field (deg<=8);
       bump = a few narrow bumps; big = low-degree random field, large amp; sym = symmetric noise;
       below-low/-mid/-high/-bump = downhill direction (size amp, sign by seed) plus as much noise as keeps start < 16pi.
env PURE=1: lower W only; mesh repaired by sliding points along the surface (W change capped at 1e-5 pi per repair move).
env GD=1: plain preconditioned gradient descent (closer to a true flow) instead of L-BFGS."""
import sys, os, json, time, numpy as np
sys.path.insert(0, '')
sys.path.insert(0,'/tmp/slides'); sys.dont_write_bytecode = True
from fastgrid import FGrid as Grid
from flow import energy, total, normals, info
SRC = ''
L = int(sys.argv[1]); GD = int(os.environ.get('GD', 0)); PURE = int(os.environ.get('PURE', 0)); STOP = float(os.environ.get('STOP', 7.5)); TAG = ('gd' if GD else '')+('pure' if PURE else '')+('' if STOP==7.5 else 'round')
g = Grid(L, 2*L+8, 4*(L+4)); fine = Grid(L, int(3.2*L), int(6.4*L))
wq = (g.w*np.sin(g.th))[:,None]; fit = lambda X: g.B[0].T@(wq*X)
pre = (1/(1.+(g.deg*(g.deg+1.))**2))[:,None]
def pad(a):
    o = np.zeros(((L+1)**2, 3)); n = min(len(a), len(o)); o[:n] = a[:n]; return o
base = L if L in (20,24,28) else 28
half = pad(np.load(SRC+f'sweep{base}_0.001.npz')['c'][0]); neg = pad(np.load(SRC+'neg20.npy'))
R0 = np.sqrt(info(g, half)['area']/(4*np.pi))
neg = neg/np.abs(g.B[0]@neg).max()
idx = np.arange(len(g.th)).reshape(2*L+8, 4*(L+4)); sig = np.roll(idx[::-1], -(L+4), axis=1).ravel()
Rm = np.array([[0.,-1,0],[1,0,0],[0,0,1]])

def noise(kind, rng):
    n = normals(g, half); P = g.B[0]@half
    def field(lmax):
        a = rng.normal(size=(L+1)**2)*(g.deg <= lmax)/(1+g.deg); return g.B[0]@a
    if kind == 'vec':
        V = np.stack([field(8) for _ in range(3)], 1); return V/np.linalg.norm(V,axis=1).max()
    if kind == 'bump':
        xyz = np.stack([np.sin(g.th)*np.cos(g.ph), np.sin(g.th)*np.sin(g.ph), np.cos(g.th)], 1); f = 0
        for _ in range(int(rng.integers(1,4))):
            p = rng.normal(size=3); p /= np.linalg.norm(p); w = rng.uniform(.18,.45)
            f = f + rng.choice([-1,1])*np.exp(-((xyz-p)**2).sum(1)/w**2)
    else:
        f = field({'low':4,'mid':8,'high':14,'big':4,'sym':8}[kind])
    V = (f/np.abs(f).max())[:,None]*n
    if kind == 'sym':
        out = 0
        for _ in range(4): out = out + V; V = V[sig]@Rm
        V = out/4; V /= np.linalg.norm(V,axis=1).max()
    return V

def straight_ok(c0, c1):
    """worst agreement of normals between small consecutive steps of the straight nudge"""
    prev = normals(g, c0); worst = 1.
    for t in np.linspace(0,1,41)[1:]:
        n = normals(g, c0+t*(c1-c0)); worst = min(worst, (n*prev).sum(1).min()); prev = n
    return float(worst)

def start(name):
    kind, seed, amp = name.split(':'); seed = int(seed); amp = float(amp)
    rng = np.random.default_rng(seed*7919+sum(map(ord, kind)))
    if kind.startswith('below-'):
        eta = fit(noise(kind[6:], rng))*R0; b = 0.2
        while energy(g, half+amp*R0*neg, False) >= 15.995*np.pi and amp > .025: amp *= 0.9
        d = (1 if seed % 2 else -1)*amp*R0*neg
        while energy(g, half+d+b*eta, False) >= 15.999*np.pi and b > 1e-5: b *= 0.8
        return half+d+b*eta, dict(noise_amp=b, down_amp=amp)
    return half + amp*fit(noise(kind, rng))*R0, {}

def measure(c):
    """energy concentration in space balls (radius .1 and .25 of R), curvature, mesh health"""
    f, fu, fv, fuu, fuv, fvv = [B@c for B in g.B]
    N = np.cross(fu,fv); J = np.linalg.norm(N,axis=1); E=(fu*fu).sum(1); F=(fu*fv).sum(1); G=(fv*fv).sum(1)
    num = (fuu*N).sum(1)*G - 2*(fuv*N).sum(1)*F + (fvv*N).sum(1)*E
    wd = g.w*num**2/(4*J**5); A = np.sum(g.w*J); R = np.sqrt(A/(4*np.pi))
    P = (f/R).astype(np.float32); Q = P[::5]
    d2 = (Q*Q).sum(1)[:,None] + (P*P).sum(1)[None,:] - 2*Q@P.T
    w32 = wd.astype(np.float32)
    return (float(((d2 < .01)@w32).max()/np.pi), float(((d2 < .0625)@w32).max()/np.pi),
            float((np.abs(num)/(2*J**3)).max()*R), float((J/np.sin(g.th)).min()/R**2))

J0 = None
def tang(c, lam):
    """tangential part of the mesh-health gradient: moves points along the surface, not the surface"""
    gp = total(g,c,1.)[1]-energy(g,c)[1]; X = g.B[0]@(pre*gp); n = normals(g,c)
    return lam*fit(X-(X*n).sum(1)[:,None]*n)

def repair(c, n=8):
    up = 0.
    for _ in range(n):
        d = tang(c, 1.); t = min(1., 0.03*R0/max(np.abs(d).max(),1e-12)); W = energy(g,c,False); p0 = total(g,c,1.,False)-W
        while t > 1e-4:
            c1 = c-t*d; W1 = energy(g,c1,False)
            if W1-W < 1e-5*np.pi and total(g,c1,1.,False)-W1 < p0: break
            t /= 2
        else: break
        c = c1; up += max(0., W1-W)
    return c, up

def slide(name, c, maxit=None):
    maxit = maxit or (12000 if GD else 3000)
    t0 = time.time(); W0 = energy(g,c,False); stages = [0.] if (GD or PURE) else [0.,1.,0.3,3.,1.]; si = 0; lam = stages[0]
    E = W0; V, gr = total(g,c,lam); S=[]; Y=[]; hi = W0; rise = 0.; agree = 1.; m = np.array(measure(c)); mx = m.copy(); mn = m.copy()
    trace_f0 = fmax = energy(fine,c,False); gap = abs(fmax-W0); mark = E; it = 0; why = 'iteration limit'; trace=[(0,W0/np.pi,*m)]; low_plateau = []; drift = 0.; mj0 = m[3]; sw = None
    frames = [c.astype(np.float32)]
    while it < maxit:
        it += 1
        q = gr.copy(); al=[]
        for s,y in zip(S[::-1],Y[::-1]):
            a = np.sum(s*q)/np.sum(y*s); al.append(a); q -= a*y
        r = pre*q
        if S: r *= np.sum(S[-1]*Y[-1])/np.sum(Y[-1]*pre*Y[-1])
        for (s,y),a in zip(zip(S,Y),al[::-1]): r += s*(a-np.sum(y*r)/np.sum(y*s))
        d = -r; gd = np.sum(gr*d)
        if gd >= 0: S=[];Y=[]; d = -pre*gr; gd = np.sum(gr*d)
        if GD and not PURE: d = d - tang(c, 1.); gd = np.sum(gr*d); gd = min(gd, -1e-3*np.sum(gr*pre*gr))
        t = 1.0 if (S or GD) else min(1.0, 0.01/np.abs(d).max())
        t = min(t, 0.05*R0/np.abs(d).max()); ok = False
        n0 = normals(g,c)
        while t > 1e-12:
            V1, gr1 = total(g,c+t*d,lam)
            if np.isfinite(V1) and V1 <= V + 1e-4*t*gd:
                a = float((normals(g,c+t*d)*n0).sum(1).min())
                if a > 0.8 or t < 1e-6: ok = True; break
            t /= 2
        stuck = not ok
        if ok:
            agree = min(agree, a); s = t*d; y = gr1-gr
            if not GD and np.sum(s*y) > 1e-14: S.append(s); Y.append(y)
            if len(S) > 30: S.pop(0); Y.pop(0)
            c = c+s; V, gr = V1, gr1; E1 = energy(g,c,False); rise = max(rise, E1-E); E = E1; hi = max(hi,E)
        if it % 20 == 0 or stuck or E < STOP*np.pi:
            m = np.array(measure(c)); mx = np.maximum(mx,m); mn = np.minimum(mn,m); ef = energy(fine,c,False); fmax = max(fmax,ef); gap = max(gap,abs(ef-E)); trace.append((it,E/np.pi,*m))
        if not GD and not PURE and si == 0 and (E < 14.5*np.pi or (it % 20 == 0 and m[3] < 0.5*mj0)):
            si = 1; lam = 1.; S=[];Y=[]; V, gr = total(g,c,lam); mark = 1e9; sw = E/np.pi
        if PURE and it % 5 == 0:
            c, dW = repair(c); drift += dW; Wm = energy(g,c,False); hi = max(hi, Wm); E = Wm; S=[] if it % 25 == 0 else S; Y=[] if it % 25 == 0 else Y; V, gr = total(g,c,0.)
        if it % 100 == 0: frames.append(c.astype(np.float32))
        if E < STOP*np.pi: why = 'reached stop'; break
        if it % 300 == 0 or stuck:
            if stuck or mark-E < 2e-3*np.pi:
                low_plateau.append((it, lam, round(E/np.pi,5)))
                si += 1
                if si >= len(stages): why = 'stalled'; break
                lam = stages[si]; S=[];Y=[]; V, gr = total(g,c,lam)
            mark = E
    frames.append(c.astype(np.float32)); i = info(fine,c)
    res = dict(name=name, L=L, gd=GD, why=why, iters=it, start=W0/np.pi, start_gap=abs(trace_f0-W0)/np.pi, highest=hi/np.pi, biggest_step_rise=rise/np.pi,
               end=E/np.pi, end_fine=energy(fine,c,False)/np.pi, fine_max=fmax/np.pi, fine_gap=gap/np.pi,
               ball10=float(mx[0]), ball25=float(mx[1]), maxH=float(mx[2]), minJ=float(mn[3]), normal_agree=agree,
               end_vol=float(i['vol']), stalls=low_plateau, mesh_help_from=sw, repair_uphill=drift/np.pi, secs=round(time.time()-t0))
    np.savez_compressed(f'out/{L}{TAG}_{name.replace(":","_")}.npz', frames=np.array(frames), trace=np.array(trace))
    return res

for name in sys.argv[2:]:
    c, extra = start(name)
    res = slide(name, c); res.update(extra); res['nudge_normal_agree'] = straight_ok(half, c)
    with open(f'out/L{L}{TAG}.jsonl','a') as f: f.write(json.dumps(res)+'\n')
    print(json.dumps(res), flush=True)
