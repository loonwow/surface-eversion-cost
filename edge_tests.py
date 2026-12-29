"""Edge-case checks for the mirror theorem.
For a loop on an immersed surface, Delta(t) is the rotation with d(r f) = Delta df.
Delta is computed from df directly (NOT from the quaternion formula in the proof),
then lifted to unit quaternions continuously. Lift closes up (+1) = same class
along that loop; lift returns negated (-1) = different class."""
import numpy as np
rng = np.random.default_rng(7)

def d(f, u, v, h=1e-6):
    return (f(u+h, v)-f(u-h, v))/(2*h), (f(u, v+h)-f(u, v-h))/(2*h)

def frame(a, b):                      # orthonormal tangent pair + right-handed normal
    a = a/np.linalg.norm(a); b = b-(a@b)*a; b /= np.linalg.norm(b)
    return np.column_stack([a, b, np.cross(a, b)])

def quat(M):                          # unit quaternion of a rotation, sign arbitrary
    K = np.array([[M[0,0]-M[1,1]-M[2,2], M[1,0]+M[0,1], M[2,0]+M[0,2], M[2,1]-M[1,2]],
                  [M[1,0]+M[0,1], M[1,1]-M[0,0]-M[2,2], M[2,1]+M[1,2], M[0,2]-M[2,0]],
                  [M[2,0]+M[0,2], M[2,1]+M[1,2], M[2,2]-M[0,0]-M[1,1], M[1,0]-M[0,1]],
                  [M[2,1]-M[1,2], M[0,2]-M[2,0], M[1,0]-M[0,1], M[0,0]+M[1,1]+M[2,2]]])/3
    return np.linalg.eigh(K)[1][:, -1]

def monodromy(f, loop, R, N=4000):
    """loop: t in [0,1] -> (u,v). Returns (+1/-1, max residual of d(rf)=Delta df)."""
    prev = first = None; err = 0
    for t in np.linspace(0, 1, N+1):
        fu, fv = d(f, *loop(t))
        A = frame(fu, fv); B = frame(R@fu, R@fv); D = B@A.T
        err = max(err, np.abs(D@fu-R@fu).max(), np.abs(D@fv-R@fv).max())
        q = quat(D)
        if prev is not None:
            if q@prev < 0: q = -q
            assert q@prev > 0.99, "sampling too coarse"
        else: first = q
        prev = q
    return int(np.sign(prev@first)), err

def torus(u, v): return np.array([(2+np.cos(v))*np.cos(u), (2+np.cos(v))*np.sin(u), np.sin(v)])
def knot(u):     return np.array([np.sin(u)+2*np.sin(2*u), np.cos(u)-2*np.cos(2*u), -np.sin(3*u)])
def knotted(u, v):
    T = (knot(u+1e-5)-knot(u-1e-5))/2e-5; T /= np.linalg.norm(T)
    a = np.cross(T, [0.123, 0.456, 0.881]); a /= np.linalg.norm(a)
    return knot(u)+0.3*(np.cos(v)*a+np.sin(v)*np.cross(T, a))
def strip(k):                         # band with k half twists; one-sided iff k odd
    return lambda u, v: np.array([(2+v*np.cos(k*u/2))*np.cos(u), (2+v*np.cos(k*u/2))*np.sin(u), v*np.sin(k*u/2)])

def mirrors():
    out = [np.diag([1., 1., -1.])]
    for _ in range(4):
        e = rng.normal(size=3); e /= np.linalg.norm(e); out.append(np.eye(3)-2*np.outer(e, e))
    return out

tau = 2*np.pi
cases = []
for name, f in [("torus", torus), ("trefoil-knotted torus", knotted)]:
    for p, q in [(1,0), (0,1), (1,1), (2,3), (3,-2)]:
        cases.append((f"{name} loop ({p},{q})", f, lambda t, p=p, q=q: (tau*p*t, tau*q*t+0.3), +1))
for k in range(8):
    cases.append((f"band with {k} half twists, core", strip(k), lambda t: (tau*t, 0.0), -1 if k % 2 else +1))
# a small contractible loop on the torus (stands in for sphere-like pieces)
cases.append(("torus small contractible loop", torus, lambda t: (1+0.4*np.cos(tau*t), 1+0.4*np.sin(tau*t)), +1))

fails = 0
for name, f, loop, want in cases:
    res = [monodromy(f, loop, R) for R in mirrors()]
    ok = all(s == want and e < 1e-6 for s, e in res); fails += not ok
    print(f"{'PASS' if ok else 'FAIL'}  {name:36s} sign={[s for s,_ in res]} expected {want:+d}")

# Plane curves: the same Delta has winding number -2 * turning number (nonzero = obstruction)
for name, c, turn in [("circle", lambda t: np.array([np.cos(t), np.sin(t)]), 1),
                      ("figure eight", lambda t: np.array([np.sin(t), np.sin(2*t)]), 0),
                      ("limacon with inner loop", lambda t: (0.5+np.cos(t))*np.array([np.cos(t), np.sin(t)]), 2)]:
    ang = []
    for t in np.linspace(0, tau, 4001):
        v = (c(t+1e-6)-c(t-1e-6))/2e-6
        ang.append(np.arctan2(-v[1], v[0]) - np.arctan2(v[1], v[0]))
    w = (np.unwrap(ang)[-1]-np.unwrap(ang)[0])/tau
    ok = round(w) == -2*turn; fails += not ok
    print(f"{'PASS' if ok else 'FAIL'}  plane curve: {name:23s} winding {w:+.3f}, expected {-2*turn:+d}")
print(f"{len(cases)+3} cases, {fails} failures")
