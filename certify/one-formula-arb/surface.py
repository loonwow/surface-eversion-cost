"""The surface F_s in cube coordinates. Works for real balls (arb) and for functions on a complex polydisc (TM, model.py) alike.
A point of the sphere is q/|q| with q on a face of the cube, so q=(1,a,b), (a,1,b) or (a,b,+-1), and r=|q|=sqrt(1+a^2+b^2)."""
import os
from flint import arb, arb_poly, ctx
from model import TM, PS, surely_positive
ctx.prec = 90
HERE = os.path.dirname(os.path.abspath(__file__))
FACES = ['x+', 'y+', 'z+', 'z-']                   # together with p -> (-x,-y,zeta) they cover the sphere; z+ and z- only for a>=0
ROWS = [tuple(map(int, l.split())) for l in open(os.path.join(HERE, 'coeffs.txt')) if l.strip() and not l.startswith('#')]
S3 = arb(3).sqrt()

class J:
    """value and derivatives (f, f_a, f_b, f_aa, f_ab, f_bb)"""
    __slots__ = ('c',)
    def __init__(s, *c): s.c = c
    def __add__(s, o):
        if isinstance(o, J): return J(*[x + y for x, y in zip(s.c, o.c)])
        return J(s.c[0] + o, *s.c[1:])
    __radd__ = __add__
    def __neg__(s): return J(*[-x for x in s.c])
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return -s + o
    def __mul__(s, o):
        if not isinstance(o, J): return J(*[x * o for x in s.c])
        f, fa, fb, faa, fab, fbb = s.c; g, ga, gb, gaa, gab, gbb = o.c
        return J(f*g, fa*g + f*ga, fb*g + f*gb, faa*g + 2*(fa*ga) + f*gaa, fab*g + fa*gb + fb*ga + f*gab, fbb*g + 2*(fb*gb) + f*gbb)
    __rmul__ = __mul__
    def chain(s, h0, h1, h2):
        """h(f), given h, h', h'' at f"""
        f, fa, fb, faa, fab, fbb = s.c
        return J(h0, h1*fa, h1*fb, h2*fa*fa + h1*faa, h2*fa*fb + h1*fab, h2*fb*fb + h1*fbb)
    def inv(s):
        i = 1 / s.c[0]; return s.chain(i, -i*i, 2*i*i*i)
    def sqrt(s):
        w = s.c[0].sqrt(); i = 1 / w; return s.chain(w, i/2, -(i*i*i)/4)

def positive(v):
    """is the real part of v surely > 0"""
    return surely_positive(v) if isinstance(v, TM) else bool(v > 0)

class Refused(Exception): pass

def maps(face, a, b):
    """jets of the six maps Psi, C1, C2, C3, Q (Q = end sphere) in the coordinates a,b of a face"""
    one, zero = a*0 + 1, a*0
    A, B, I, O = J(a, one, zero, zero, zero, zero), J(b, zero, one, zero, zero, zero), J(one, zero, zero, zero, zero, zero), J(*[zero]*6)
    q = {'x+': (I, A, B), 'y+': (A, I, B), 'z+': (A, B, I), 'z-': (A, B, -I)}[face]
    rr = q[0]*q[0] + q[1]*q[1] + q[2]*q[2]
    if not positive(rr.c[0]): raise Refused
    r = rr.sqrt(); x, y, t = q
    # z = a1/b1 in homogeneous coordinates: |a1|^2=(r-t)/2=:m, |b1|^2=(r+t)/2=:n, a1*conj(b1)=(x+iy)/2=:p1+i p2
    m, n, p1, p2 = (r - t)*(arb(1)/2), (r + t)*(arb(1)/2), x*(arb(1)/2), y*(arb(1)/2)
    pw = [(I, O)]
    for _ in range(4): u, v = pw[-1]; pw.append((u*p1 - v*p2, u*p2 + v*p1))
    mp, np_ = [I], [I]
    for _ in range(4): mp.append(mp[-1]*m); np_.append(np_[-1]*n)
    memo = {}
    def mono(j, k):                                 # (Re, Im) of z^j conj(z)^k * |b1|^8
        if (j, k) not in memo:
            lo, hi = min(j, k), max(j, k); c = mp[lo]*np_[4 - hi]; u, v = pw[hi - lo]
            memo[j, k] = (c*u, c*v if j >= k else -(c*v))
        return memo[j, k]
    def herm(P, R):
        """Re(P * conj(R)) for polynomials P,R in z given as {power: (re, im)}"""
        s = O
        for j, (pr, pi) in P.items():
            for k, (qr, qi) in R.items():
                cr, ci = pr*qr + pi*qi, pi*qr - pr*qi          # P_j * conj(R_k)
                u, v = mono(j, k); s = s + u*cr - v*ci
        return s
    o, z0, h = arb(1), arb(0), arb(1)/2
    D  = {4: (o, z0), 2: (2*S3, z0), 0: (-o, z0)}
    Ds = {4: (o, z0), 2: (-2*S3, z0), 0: (-o, z0)}
    N  = [{3: (z0, o), 1: (z0, -o)}, {3: (o, z0), 1: (o, z0)}, {4: (z0, h), 0: (z0, h)}]
    DD = herm(D, D); ND = [herm(c, D) for c in N]
    num = [ND[0], ND[1], ND[2] + DD*h]
    den = (herm(N[0], N[0]) + herm(N[1], N[1]) + herm(N[2], N[2]))*h - herm(Ds, D)*(arb(1)/8) + ND[2] + DD*(arb(1)/4)
    if not positive(den.c[0]): raise Refused
    iv = den.inv(); psi = [c*iv for c in num]
    ir = r.inv(); P = [x*ir, y*ir, t*ir]
    pows = [[I, c, c*c, c*c*c] for c in P]
    out = [psi] + [[O, O, O] for _ in range(3)]
    for k, i, j, l, *co in ROWS:
        if k > 3: continue
        mon = pows[0][i]*pows[1][j]*pows[2][l]
        for e in range(3):
            if co[e]: out[k][e] = out[k][e] + mon*(arb(co[e])/65536)
    out.append([P[1]*6, P[0]*6, P[2]*(-6)])
    return out

def integrand(face, a, b):
    """g(s) and n(s), polynomials in s, with H^2 dA = n^2 / (4 g^(5/2)) da db. g is the squared area factor."""
    T = PS if isinstance(a, TM) else arb_poly
    M = maps(face, a, b); u = arb(3)/2
    def poly(e, d):                                 # component e, derivative d, of F_s=(1-s^2)(Psi+u s C1+u^2 s^2 C2+u^3 s^3 C3)+s^5 Q
        w = [M[0][e].c[d], M[1][e].c[d]*u, M[2][e].c[d]*u**2, M[3][e].c[d]*u**3]; z = w[0]*0
        return T([w[0], w[1], w[2] - w[0], w[3] - w[1], -w[2], M[4][e].c[d] - w[3]])
    Fa, Fb, Faa, Fab, Fbb = [[poly(e, d) for e in range(3)] for d in range(1, 6)]
    dot = lambda p, q: p[0]*q[0] + p[1]*q[1] + p[2]*q[2]
    n = [Fa[1]*Fb[2] - Fa[2]*Fb[1], Fa[2]*Fb[0] - Fa[0]*Fb[2], Fa[0]*Fb[1] - Fa[1]*Fb[0]]
    return dot(n, n), dot(Fa, Fa)*dot(Fbb, n) - 2*(dot(Fa, Fb)*dot(Fab, n)) + dot(Fb, Fb)*dot(Faa, n)
