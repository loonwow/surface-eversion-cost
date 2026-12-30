"""Functions on a complex polydisc |x|<=1, |y|<=1 as: polynomial of total degree <= D with arb coefficients, plus an error e.
Meaning: f is analytic on the polydisc and |f - polynomial| <= e there. The polynomial is stored in one variable, x^i y^j -> t^(i+W j)."""
from flint import arb, arb_poly
D = 5; W = 2*D + 1
KEEP = [i + j <= D for j in range(2*D + 1) for i in range(W)]
ZERO = arb(0)
def up(x): return x.abs_upper()
class Bad(Exception): pass
class TM:
    __slots__ = ('p', 'e', '_n')
    def __init__(s, p, e=ZERO): s.p = p; s.e = e; s._n = None
    def rest(s):                                    # sup |f - f(0) term|
        c = s.p.coeffs(); return up(sum((up(x) for x in c[1:]), ZERO) + s.e)
    def norm(s):                                    # sup |f|
        if s._n is None: s._n = up(sum((up(x) for x in s.p.coeffs()), ZERO) + s.e)
        return s._n
    def __add__(s, o):
        if isinstance(o, TM): return TM(s.p + o.p, up(s.e + o.e))
        return TM(s.p + arb_poly([o]), s.e)
    __radd__ = __add__
    def __neg__(s): return TM(-s.p, s.e)
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return -s + o
    def __mul__(s, o):
        if not isinstance(o, TM):
            o = arb(o); return TM(s.p*o, up(s.e*up(o)))
        if len(s.p) == 0 and s.e == 0 or len(o.p) == 0 and o.e == 0: return TM(arb_poly())
        c = (s.p*o.p).coeffs(); drop = ZERO
        for k, x in enumerate(c):
            if not KEEP[k]: drop += up(x); c[k] = ZERO
        return TM(arb_poly(c), up(drop + s.norm()*o.e + o.norm()*s.e))
    __rmul__ = __mul__
    def __truediv__(s, k): return s*(1/arb(k))
    def _split(s):                                  # f = c (1+u), sup|u| = q < 1
        c = s.p[0]
        if not c > 0 and not c < 0: raise Bad
        u = s*(1/c) - 1; q = u.norm()
        if not q < 1: raise Bad
        return c, u, up(arb(q)**(D + 1)/(1 - q))
    def _series(u, co, tail):
        r = TM(arb_poly([co[-1]]))
        for a in reversed(co[:-1]): r = r*u + a
        return TM(r.p, up(r.e + tail))
    def __rtruediv__(s, k):                         # 1/(1+u) = sum (-u)^k
        c, u, t = s._split(); return TM._series(u, [arb((-1)**i) for i in range(D + 1)], t)*(k/c)
    def sqrt(s):                                    # binomial series, all coefficients at most 1
        c, u, t = s._split()
        if not c > 0: raise Bad
        b = [arb(1)]
        for i in range(D): b.append(b[-1]*(arb(1)/2 - i)/(i + 1))
        return TM._series(u, b, t)*c.sqrt()
def surely_positive(f): return bool(f.p[0] - f.rest() > 0)
class PS:
    """polynomial in s whose coefficients are TMs"""
    def __init__(s, c): s.c = list(c)
    def __mul__(s, o):
        if not isinstance(o, PS): return PS([x*o for x in s.c])
        r = [None]*(len(s.c) + len(o.c) - 1)
        for i, x in enumerate(s.c):
            for j, y in enumerate(o.c): z = x*y; r[i+j] = z if r[i+j] is None else r[i+j] + z
        return PS(r)
    __rmul__ = __mul__
    def __add__(s, o):
        a, b = (s.c, o.c) if len(s.c) >= len(o.c) else (o.c, s.c)
        return PS([x + b[i] if i < len(b) else x for i, x in enumerate(a)])
    def __sub__(s, o): return s + o*(-1)
