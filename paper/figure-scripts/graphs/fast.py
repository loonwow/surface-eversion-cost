# Fast energy for the family F_s, exact derivatives (2nd-order jets), numpy only. ORDINARY NUMERICS.
# params: a,b,c,d,e,f,g (the path of the paper: 7,5,1/3,4,2/3,3,5), height h (3/16), last coefficient k (1)
#   F_s = Psi_h + s((a-b r)wbar + c w^3, d z - e Im w^2) + s^2(-i f wbar z, -g r) + s^3 k (i wbar, -z),  r=|w|^2
import numpy as np
class J:  # jet: (v, a, b, aa, ab, bb) plain derivatives
    def __init__(s, c): s.c = c
    def __add__(s, o): return J(s.c + o.c) if isinstance(o, J) else J(np.concatenate([(s.c[:1] + o), s.c[1:]]))
    __radd__ = __add__
    def __neg__(s): return J(-s.c)
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, J): return J(s.c * o)
        x, y = s.c, o.c
        return J(np.stack([x[0]*y[0], x[0]*y[1]+x[1]*y[0], x[0]*y[2]+x[2]*y[0],
            x[0]*y[3]+2*x[1]*y[1]+x[3]*y[0], x[0]*y[4]+x[1]*y[2]+x[2]*y[1]+x[4]*y[0], x[0]*y[5]+2*x[2]*y[2]+x[5]*y[0]]))
    __rmul__ = __mul__
    def inv(s):
        x = s.c; v = 1/x[0]
        return J(np.stack([v, -x[1]*v*v, -x[2]*v*v, 2*x[1]**2*v**3-x[3]*v*v, 2*x[1]*x[2]*v**3-x[4]*v*v, 2*x[2]**2*v**3-x[5]*v*v]))
def nodes(n, m):
    # half sphere by the symmetry (x,y,z)->(-x,-y,z), weights doubled
    x, wx = np.polynomial.legendre.leggauss(n); ph = (np.arange(m)+.5)*np.pi/m
    Z, P = np.meshgrid(x, ph, indexing='ij'); W = np.repeat(wx[:, None], m, 1)*np.pi/m*2
    R = np.sqrt(1-Z*Z); p = np.stack([R*np.cos(P), R*np.sin(P), Z]).reshape(3, -1)
    e1 = np.stack([-np.sin(P), np.cos(P), 0*P]).reshape(3, -1); e2 = np.cross(p, e1, axis=0)
    return p, e1, e2, W.ravel()
class Fam:
    def __init__(S, n=24, m=24, pts=None):
        p, e1, e2, S.w = nodes(n, m) if pts is None else pts
        S.p = p
        X, Y, Z = [J(np.stack([p[i], e1[i], e2[i], -p[i], 0*p[i], -p[i]])) for i in range(3)]
        r = X*X + Y*Y; q3 = 3**.5; o = 0*X
        # halfway shape: A, C divided by (1+|z|^2)^4/16... exact quartics in X,Y,Z
        A1 = -.5*(Y*Z*(1-X*X)) - q3/4*(Y*r); A2 = -.5*(X*Z*(1-Y*Y)) + q3/4*(X*r)
        N3 = X*Y*(.25*(X*X-Y*Y) + q3/2*Z); D2 = Z*Z + X*X*Y*Y + .75*(r*r) - q3*(Z*(X*X-Y*Y))
        S.A = (A1, A2, N3, D2); C0 = .25*(r - X*X*Y*Y)   # C = C0 + 2h N3 + h^2 D2
        S.C0 = C0
        rew3 = X*X*X - 3*(X*Y*Y); imw3 = 3*(X*X*Y) - Y*Y*Y
        S.terms = [(X, -Y, o), (-(r*X), r*Y, o), (rew3, imw3, o), (o, o, Z), (o, o, -2*(X*Y)),
                   (-(Y*Z), -(X*Z), o), (o, o, -r), (Y, X, -Z)]   # a b c d e | f g | k ; -i wbar z = (-y z, -x z)
        S.T = np.stack([np.stack([t.c[1:] for t in F]) for F in S.terms])  # (8, 3, 5, N)
        S.V = np.stack([np.stack([t.c[0] for t in F]) for F in S.terms])
        S.cache = {}
    def psi(S, h, val=False):
        h = float(h)
        if (h, val) in S.cache: return S.cache[h, val]
        A1, A2, N3, D2 = S.A; C = (S.C0 + 2*h*N3 + h*h*D2).inv()
        F = [A1*C, A2*C, (N3 + h*D2)*C]
        out = np.stack([f.c[0] for f in F]) if val else np.stack([f.c[1:] for f in F])
        if len(S.cache) > 400: S.cache.clear()
        S.cache[h, val] = out
        return out
    def coef(S, P, s):
        # P (...,9) = a b c d e f g h k ; s broadcast ; coefficients of Psi and the 8 terms, scaled to stay bounded
        s = np.asarray(s, float); k = (1+s*s)**-1.5
        c = np.empty(np.broadcast_shapes(P.shape[:-1], s.shape) + (9,)); c[..., 0] = k
        for i in range(5): c[..., 1+i] = P[..., i]*s*k
        for i in (5, 6): c[..., 1+i] = P[..., i]*s*s*k
        c[..., 8] = P[..., 8]*s**3*k
        return c
    def jets(S, c, h):
        B = np.concatenate([S.psi(h)[None], S.T]); return np.tensordot(c, B, (c.ndim-1, 0))  # (...,3,5,N)
    def dens(S, F):
        a, b, aa, ab, bb = [F[..., :, i, :] for i in range(5)]
        d = lambda x, y: (x*y).sum(-2)
        N = np.stack([a[..., 1, :]*b[..., 2, :]-a[..., 2, :]*b[..., 1, :], a[..., 2, :]*b[..., 0, :]-a[..., 0, :]*b[..., 2, :], a[..., 0, :]*b[..., 1, :]-a[..., 1, :]*b[..., 0, :]], -2)
        g = d(N, N); E, Fm, G = d(a, a), d(a, b), d(b, b)
        M = E*d(bb, N) - 2*Fm*d(ab, N) + G*d(aa, N)
        return M, g, E+G
    def W(S, P, s, crease=False):
        """energy/pi for one parameter vector P (len 7..9) at times s (array). crease: also min of sqrt(g)/(E+G)*2 (1 = conformal, 0 = crease)"""
        P = np.asarray(P, float); P = np.concatenate([P, [3/16, 1][len(P)-7:]]) if len(P) < 9 else P
        F = S.jets(S.coef(P, np.atleast_1d(s)), P[7]); M, g, tr = S.dens(F)
        W = (M*M/(4*g**2.5)*S.w).sum(-1)/np.pi
        return (W, (2*np.sqrt(g)/tr).min(-1), ) if crease else W
OUR = np.array([7, 5, .25, 4, .5, 3, 5, 3/16, 1]); TIDY = np.array([7, 5, .25, 4, .25, 4, 4, 3/16, 1])
if __name__ == '__main__':
    import time
    s = np.array([0, .01, .15, .3, .5, .57, 1, 2, 5, 1000])
    for n in (16, 20, 24, 32, 48, 64):
        f = Fam(n, n); t = time.time(); w = f.W(OUR, s); t = time.time()-t; print(n, np.round(w, 7), '%.2f ms each' % (t*100))
    import path; print([round(path.energy(x), 7) for x in s])
    f = Fam(48, 48); print(np.round(f.W(TIDY, s, 1), 6))
