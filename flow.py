"""Numerical experiment (NOT a proof): push the 16pi Morin halfway sphere both ways
and lower its Willmore energy. Spherical-harmonic surface, hand-written gradient, L-BFGS."""
import numpy as np, sys, time

def legendre(L, x):
    s = np.sqrt(1-x*x); P = np.zeros((L+1, L+1, x.size))
    P[0,0] = np.sqrt(1/(4*np.pi))
    for m in range(1, L+1): P[m,m] = np.sqrt((2*m+1)/(2*m))*s*P[m-1,m-1]
    for m in range(L+1):
        for l in range(m+1, L+1):
            a = np.sqrt((4*l*l-1)/(l*l-m*m))
            b = np.sqrt((2*l+1)*((l-1)**2-m*m)/((2*l-3)*(l*l-m*m))) if l-2 >= m else 0
            P[l,m] = a*x*P[l-1,m] - (b*P[l-2,m] if l-2 >= m else 0)
    return P

class Grid:
    def __init__(s, L, nt, nf):
        x, w = np.polynomial.legendre.leggauss(nt); st = np.sqrt(1-x*x); th = np.arccos(x)
        ph = 2*np.pi*(np.arange(nf)+0.5)/nf
        s.th = np.repeat(th, nf); s.ph = np.tile(ph, nt)
        s.w = np.repeat(w/st, nf)*2*np.pi/nf
        P = legendre(L, x); B = [[] for _ in range(6)]; deg = []
        for l in range(L+1):
            for m in range(l+1):
                p = P[l,m]
                dp = (l*x*p - (np.sqrt((2*l+1)*(l*l-m*m)/(2*l-1))*P[l-1,m] if l > m else 0))/st
                ddp = -x/st*dp - (l*(l+1)-m*m/st**2)*p
                k = 1 if m == 0 else np.sqrt(2)
                trig = [(np.cos(m*ph), -m*np.sin(m*ph), -m*m*np.cos(m*ph))]
                if m: trig.append((np.sin(m*ph), m*np.cos(m*ph), -m*m*np.sin(m*ph)))
                for T, dT, ddT in trig:
                    for i, (a, b) in enumerate([(p,T),(dp,T),(p,dT),(ddp,T),(dp,dT),(p,ddT)]):
                        B[i].append(k*np.outer(a, b).ravel())
                    deg.append(l)
        s.B = [np.array(b).T for b in B]; s.deg = np.array(deg)

def energy(g, c, grad=True):
    _, fu, fv, fuu, fuv, fvv = [B@c for B in g.B]
    N = np.cross(fu, fv); J = np.linalg.norm(N, axis=1)
    E = (fu*fu).sum(1); F = (fu*fv).sum(1); G = (fv*fv).sum(1)
    e = (fuu*N).sum(1); f = (fuv*N).sum(1); h = (fvv*N).sum(1)
    num = e*G - 2*f*F + h*E
    W = np.sum(g.w*num**2/(4*J**5))
    if not grad: return W
    w = g.w[:,None]; a = (num/(2*J**5))[:,None]
    gN = a*(G[:,None]*fuu - 2*F[:,None]*fuv + E[:,None]*fvv) - (1.25*num**2/J**7)[:,None]*N
    gu = 2*a*(h[:,None]*fu - f[:,None]*fv) + np.cross(fv, gN)
    gv = 2*a*(e[:,None]*fv - f[:,None]*fu) + np.cross(gN, fu)
    d = [gu, gv, a*G[:,None]*N, -2*a*F[:,None]*N, a*E[:,None]*N]
    return W, sum(B.T@(w*x) for B, x in zip(g.B[1:], d))

def total(g, c, lam, grad=True):
    """Willmore energy + lam*(shape-of-coordinates penalty). The penalty only keeps the
    coordinate grid healthy; it does not depend on W and W is always reported on its own."""
    if not lam: return energy(g, c, grad)
    fu, fv = g.B[1]@c, g.B[2]@c; N = np.cross(fu, fv); J = np.linalg.norm(N, axis=1)
    st = np.sin(g.th); A = np.sum(g.w*J); k = (g.deg*(g.deg+1.))[:,None]
    D = 0.5*np.sum(k*c*c); I = np.sum(g.w*st*st/J); q = 1/(4*np.pi)**2
    pen = D/A + q*A*I
    if not grad: return energy(g, c, False) + lam*pen
    W, gr = energy(g, c)
    gJ = (g.w*(-D/A**2 + q*I - q*A*st*st/J**2)/J)[:,None]*N
    gr = gr + lam*(k*c/A + g.B[1].T@np.cross(fv, gJ) + g.B[2].T@np.cross(gJ, fu))
    return W + lam*pen, gr

def info(g, c):
    f, fu, fv, fuu, fuv, fvv = [B@c for B in g.B]
    N = np.cross(fu, fv); J = np.linalg.norm(N, axis=1); n = N/J[:,None]
    E=(fu*fu).sum(1); F=(fu*fv).sum(1); G=(fv*fv).sum(1)
    H = ((fuu*n).sum(1)*G - 2*(fuv*n).sum(1)*F + (fvv*n).sum(1)*E)/(2*J*J)
    A = np.sum(g.w*J); R = np.sqrt(A/(4*np.pi))
    dens = J/np.sin(g.th)/R**2
    cen = (g.w*J)@f/A
    V = np.sum(g.w*J*((f-cen)*n).sum(1))/3
    return dict(area=A, minJ=dens.min(), meanH=np.sum(g.w*J*H)/A*R, vol=V/(4/3*np.pi*R**3))

def normals(g, c):
    N = np.cross(g.B[1]@c, g.B[2]@c); return N/np.linalg.norm(N, axis=1)[:,None]

def morin(th, ph, c0=0.5):
    z = np.tan(th/2)*np.exp(1j*ph); r = 2*np.sqrt(3); D = z**4 + r*z**2 - 1
    X = np.stack([(1j*(z**3-z)/D).real, ((z**3+z)/D).real, (0.5j*(z**4+1)/D).real + c0], 1)
    return X/(X*X).sum(1)[:,None]

def lbfgs(g, c, pre, iters, log, m=30, proj=lambda x:x, stop=4.001, check=False, lam=0., frames=None):
    W, gr = total(g, c, lam); gr = proj(gr); peak = energy(g, c, False); worst = 9.; S=[]; Y=[]; hist=[]
    for it in range(iters):
        q = gr.copy(); al=[]
        for s, y in zip(S[::-1], Y[::-1]):
            a = np.sum(s*q)/np.sum(y*s); al.append(a); q -= a*y
        r = pre*q
        if S: r *= np.sum(S[-1]*Y[-1])/np.sum(Y[-1]*pre*Y[-1])
        for (s, y), a in zip(zip(S, Y), al[::-1]):
            r += s*(a - np.sum(y*r)/np.sum(y*s))
        d = -r; gd = np.sum(gr*d)
        if gd >= 0: S=[];Y=[]; d = -pre*gr; gd = np.sum(gr*d)
        t = 1.0 if S else min(1.0, 0.01/np.abs(d).max())
        step = np.abs(d).max()
        t = min(t, 0.05/step)          # small moves, so the path stays a continuous deformation
        while True:
            W1, gr1 = total(g, c+t*d, lam)
            if np.isfinite(W1) and W1 <= W + 1e-4*t*gd: break
            t /= 2
            if t < 1e-12: return c, hist
        gr1 = proj(gr1)
        if check:                       # look inside the step too, not just its ends
            n0 = normals(g, c)
            peak = max(peak, energy(g, c+.5*t*d, False))
            for q0 in (.5,1.):
                worst = min(worst, (normals(g, c+q0*t*d)*n0).sum(1).min())
        s = t*d; y = gr1-gr
        if np.sum(s*y) > 1e-14: S.append(s); Y.append(y)
        if len(S) > m: S.pop(0); Y.pop(0)
        c = c + s; W, gr = W1, gr1; E = energy(g, c, False); hist.append(E)
        if frames is not None and it % 10 == 0: frames.append((E, c.copy()))
        if it % log == 0: hist_info = info(g, c); print(f"  it {it:5d}  W/pi {E/np.pi:.4f}  minJ {hist_info['minJ']:.3g}  meanH {hist_info['meanH']:+.3f}  vol {hist_info['vol']:+.3f}", flush=True)
        if E/np.pi < stop: break
    if check: print(f'  steps {len(hist)}, highest W/pi inside any step {peak/np.pi:.4f}, worst normal agreement within a step {worst:.3f}')
    return c, hist

if __name__ == "__main__":
    L = int(sys.argv[1]); sgn = int(sys.argv[2]); nt, nf = 2*L+8, 4*(L+4); t0 = time.time()
    g = Grid(L, nt, nf); fine = Grid(L, 4*L, 8*L); wq = (g.w*np.sin(g.th)**1)[:,None]*np.sin(g.th)[:,None]**0
    wq = (g.w*np.sin(g.th))[:,None]; fit = lambda X: g.B[0].T@(wq*X)     # orthonormal basis
    idx = np.arange(nt*nf).reshape(nt, nf); sig = np.roll(idx[::-1], -nf//4, axis=1).ravel()   # theta->pi-theta, phi->phi+90
    R = np.array([[0.,-1,0],[1,0,0],[0,0,1]])                              # X(sig) = R X
    def sym(c):
        out = 0; X = g.B[0]@c
        for _ in range(4): out = out + X; X = X[sig]@R                     # R^-1 applied to rows
        return fit(out/4)
    X0 = morin(g.th, g.ph); print("symmetry error of exact shape", np.abs(X0[sig]-X0@R.T).max())
    c = fit(X0); pre = (1/(1.+(g.deg*(g.deg+1.))**2))[:,None]
    print(f"L={L} fitted halfway W/pi {energy(g,c,False)/np.pi:.4f}, after symmetrising {energy(g,sym(c),False)/np.pi:.4f}")
    # gradient self-test
    rng = np.random.default_rng(0); d = rng.normal(size=c.shape)*pre; h = 1e-6
    print("penalty gradient test", (total(g,c+h*d,1.,False)-total(g,c-h*d,1.,False))/(2*h), np.sum(total(g,c,1.)[1]*d))
    print("gradient test", (energy(g,c+h*d,False)-energy(g,c-h*d,False))/(2*h), np.sum(energy(g,c)[1]*d))
    print("stage 1: relax while keeping the symmetry")
    c, _ = lbfgs(g, sym(c), pre, 400, 50, proj=sym, stop=16.0005)
    print(f"halfway shape W/pi {energy(g,c,False)/np.pi:.5f}  fine grid {energy(fine,c,False)/np.pi:.5f}")
    n = normals(g, c); np.save(f"/tmp/half{L}.npy", c)
    # push one way; first plain descent, then with the coordinate-health penalty; stop well under 8pi,
    # where a theorem (Kuwert-Schaetzle) takes over and guarantees a round sphere
    c1 = c + sgn*0.005*fit(n); frames = [(energy(g,c,False), c), (energy(g,c1,False), c1)]
    print(f"stage 2, push {sgn:+d}: start W/pi {frames[1][0]/np.pi:.5f}")
    c1, h1 = lbfgs(g, c1, pre, 400, 50, check=True, stop=14.5, frames=frames)
    c2, h2 = lbfgs(g, c1, pre, 1500, 100, check=True, lam=1.0, stop=7.5, frames=frames)
    frames.append((h2[-1], c2)); hist = np.array(h1+h2)/np.pi
    r = info(fine, c2); print(f"  END W/pi {hist[-1]:.4f} fine {energy(fine,c2,False)/np.pi:.4f}; largest uphill step {np.diff(hist).max():.5f}", {k: round(float(v),4) for k,v in r.items()}, f"{time.time()-t0:.0f}s", flush=True)
    # re-measure the whole saved path on a much finer grid
    print("  fine-grid max along path", max(energy(fine,x,False) for _,x in frames)/np.pi, " largest coarse/fine gap", max(abs(energy(fine,x,False)-e) for e,x in frames)/np.pi, " min area density", min(info(fine,x)["minJ"] for _,x in frames))
    np.savez(f"/tmp/path{L}{sgn:+d}.npz", W=np.array([e for e,_ in frames]), c=np.array([x for _,x in frames]), hist=hist)
