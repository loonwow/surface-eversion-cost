"""Rigorous upper bounds for the H^2 dA density on a complex neighbourhood.
W = a power series in (X,Y), |X|,|Y| <= 1, kept up to total degree K, plus a bound t for the sum of absolute values
of everything left out.  The coefficients are numbers, or polynomials in the time s; then "absolute value" means
sum |c_k| SM^k, a bound for all complex |s| <= SM.  Sums of absolute values are submultiplicative, so products and
inverses are safe, and |value| <= norm at every complex point of the polydisc."""
from flint import arb, arb_poly
from surface import *
K = 7
SM = arb(21)/20
ZERO = arb(0)
def up(v):
    if isinstance(v, arb): return v.abs_upper()
    t = ZERO
    for c in reversed(v.coeffs()): t = t*SM + c.abs_upper()
    return t.abs_upper()
class Fail(Exception): pass
class W:
    __slots__ = ("c","t")
    def __init__(self, c, t=ZERO): self.c = c; self.t = t
    def __add__(p, q):
        if not isinstance(q, W): q = W({(0,0): arb(q)})
        c = dict(p.c)
        for e, v in q.c.items(): c[e] = c[e] + v if e in c else v
        return W(c, up(p.t + q.t))
    __radd__ = __add__
    def __neg__(p): return W({e: -v for e, v in p.c.items()}, p.t)
    def __sub__(p, q): return p + (-q)
    def __rsub__(p, q): return (-p) + q
    def sizes(p):
        d = [ZERO]*(K+1)
        for (i,j), v in p.c.items(): d[i+j] = d[i+j] + up(v)
        return d
    def norm(p): return up(sum(p.sizes(), p.t))
    def __mul__(p, q):
        if not isinstance(q, W): return W({e: v*q for e, v in p.c.items()}, up(p.t*up(arb(q))))
        c = {}
        for (i,j), v in p.c.items():
            for (a,b), w in q.c.items():
                if i+j+a+b <= K:
                    e = (i+a,j+b); c[e] = c[e] + v*w if e in c else v*w
        P = p.sizes(); Q = q.sizes()
        t = sum((P[i]*Q[j] for i in range(K+1) for j in range(K+1-i, K+1)), ZERO)      # degree > K
        return W(c, up(t + up(sum(P, p.t))*q.t + p.t*sum(Q, ZERO)))
    __rmul__ = __mul__
    def inv(p):
        """q = truncated 1/p, e = 1 - p q, and 1/p = q/(1-e) when |e| < 1"""
        a = 1/p.c[(0,0)]; u = 1 - p*a; u.t = ZERO
        q = W({(0,0): arb(1)}); s = q
        for _ in range(K): s = s*u; s.t = ZERO; q = q + s
        q = q*a; e = (1 - p*q).norm()
        if not e < 1: raise Fail
        return W(q.c, up(q.t + q.norm()*e/(1-e)))
    def __rtruediv__(p, one): return p.inv()*one

def patch_mg(x0, y0, R, k, charts=(1,2)):
    """m and g as W with coefficients polynomial in s, for |x-x0|, |y-y0| <= R (complex)"""
    V = pieces(W({(0,0): x0, (1,0): R}), W({(0,0): y0, (0,1): R}), k, W({(0,0): arb(1)}))[:4]
    out = {}
    for c in charts:
        o = (0,1,2,3) if c == 1 else (3,2,1,0)
        def join(i, j):
            w = [V[q][i].c[j] for q in o]; es = set().union(*(a.c for a in w))
            return W({e: arb_poly([a.c.get(e, ZERO) for a in w]) for e in es}, up(sum((a.t*SM**n for n, a in enumerate(w)), ZERO)))
        out[c] = mg([[join(i, j) for i in range(3)] for j in range(6)])
    return out

def density_bound(MG, s0, Rs):
    """M with |m^2/(4 g^(5/2))| <= M on the polydisc and for complex |s-s0| <= Rs.
    It is found only if |g - g(centre)| < g(centre) there, so g is not 0 and its square root is analytic."""
    m, g = MG; line = arb_poly([s0, Rs])
    def size(w):
        t = w.t
        for v in w.c.values():
            for c in v(line).coeffs(): t = t + c.abs_upper()
        return t
    if (0,0) not in g.c: raise Fail
    g0 = g.c[(0,0)](s0); low = g0 - (size(g) - g0.abs_lower())
    if not (g0 > 0 and low > 0): raise Fail
    return up(size(m)**2/(4*low**2*low.sqrt()))
