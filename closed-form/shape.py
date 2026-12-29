"""Exact set-up of the 16pi halfway shape and its downhill direction, over ANY field containing sqrt3 and i.
Two fields are provided: Ex = Q(sqrt3, i) (exact), and Fq(p) = the field with p^2 elements (a 'prime clock').
z and w stand for z and its conjugate and are treated as independent variables.  Pure Python, no packages."""
from fractions import Fraction as Fr
import random

class Ex:                                   # a + b*s + (c + d*s)*i , s = sqrt 3
    __slots__ = ("v",)
    def __init__(x, *v): x.v = tuple(Fr(t) for t in v) + (Fr(0),)*(4-len(v))
    def __add__(x, y): return Ex(*[a+b for a, b in zip(x.v, y.v)])
    def __sub__(x, y): return Ex(*[a-b for a, b in zip(x.v, y.v)])
    def __neg__(x): return Ex(*[-a for a in x.v])
    def __mul__(x, y):
        a,b,c,d = x.v; e,f,g,h = y.v
        return Ex(a*e+3*b*f-c*g-3*d*h, a*f+b*e-c*h-d*g, a*g+3*b*h+c*e+3*d*f, a*h+b*g+c*f+d*e)
    def inv(x):
        a,b,c,d = x.v; p, q = a*a+3*b*b+c*c+3*d*d, 2*(a*b+c*d)          # |x|^2 = p + q s
        n = p*p-3*q*q; m = Ex(p/n, -q/n); return Ex(a,b,-c,-d)*m
    def zero(x): return not any(x.v)
class ExF:
    name = "exact"; s = Ex(0,1); i = Ex(0,0,1)
    def __call__(F, n, d=1): return Ex(Fr(n, d))
    def rnd(F, R=9): return Ex(Fr(random.randint(-R,R), random.randint(1,5)), 0, Fr(random.randint(-R,R), random.randint(1,5)))

class Fq:                                   # F_p[t]/(t^2 - nu), nu a non-square; every element of F_p has a root here
    def __init__(F, p):
        F.p = p; F.name = f"mod {p}"
        F.nu = next(n for n in range(2, p) if pow(n, (p-1)//2, p) == p-1)
        class E:
            __slots__ = ("a","b")
            def __init__(x, a, b=0): x.a = a % p; x.b = b % p
            def __add__(x, y): return E(x.a+y.a, x.b+y.b)
            def __sub__(x, y): return E(x.a-y.a, x.b-y.b)
            def __neg__(x): return E(-x.a, -x.b)
            def __mul__(x, y): return E(x.a*y.a+F.nu*x.b*y.b, x.a*y.b+x.b*y.a)
            def inv(x):
                n = (x.a*x.a-F.nu*x.b*x.b) % p
                if n == 0: raise ZeroDivisionError
                k = pow(n, -1, p); return E(x.a*k, -x.b*k)
            def zero(x): return x.a == 0 and x.b == 0
        F.E = E; F.s = F.root(3); F.i = F.root(-1)
    def root(F, n):
        n %= F.p; r = next((x for x in range(F.p) if x*x % F.p == n), None)
        if r is not None: return F.E(r)
        m = n*pow(F.nu, -1, F.p) % F.p; return F.E(0, next(x for x in range(F.p) if x*x % F.p == m))
    def __call__(F, n, d=1): return F.E(n*pow(d, -1, F.p))
    def rnd(F, R=0): return F.E(random.randrange(F.p), random.randrange(F.p))

class Jet:                                  # Taylor polynomial in (dz, dw), degree <= 2 in each: exact derivatives
    __slots__ = ("F","c")
    def __init__(x, F, c): x.F = F; x.c = c
    @staticmethod
    def const(F, k): return Jet(F, [k]+[F(0)]*8)
    def lift(x, y): return y if isinstance(y, Jet) else Jet.const(x.F, x.F(y) if isinstance(y, int) else y)
    def __add__(x, y): return Jet(x.F, [a+b for a, b in zip(x.c, x.lift(y).c)])
    def __sub__(x, y): return Jet(x.F, [a-b for a, b in zip(x.c, x.lift(y).c)])
    def __neg__(x): return Jet(x.F, [-a for a in x.c])
    def __mul__(x, y):
        y = x.lift(y); r = [x.F(0)]*9
        for a in range(9):
            if x.c[a].zero(): continue
            for b in range(9):
                if a//3+b//3 < 3 and a%3+b%3 < 3 and not y.c[b].zero(): r[a+b] = r[a+b] + x.c[a]*y.c[b]
        return Jet(x.F, r)
    def inv(x):
        k = x.c[0].inv(); e = Jet(x.F, [x.F(0)]+[-(a*k) for a in x.c[1:]]); r = Jet.const(x.F, x.F(1))
        for _ in range(4): r = r*e + 1
        return r*k
    def __truediv__(x, y): return x*x.lift(y).inv()
    def dz(x): F = x.F; c = x.c; return Jet(F, c[3:6]+[F(2)*t for t in c[6:9]]+[F(0)]*3)
    def dw(x):
        F = x.F; r = []
        for k in range(0, 9, 3): r += [x.c[k+1], F(2)*x.c[k+2], F(0)]
        return Jet(F, r)

def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]

class Shape:
    """All quantities at a point (z0,w0), as Jets. `bug` switches in deliberately wrong formulas (to test the filter)."""
    def __init__(S, F, z0, w0, logs=None, c0=None, bug=None):
        S.F = F; one, zero = F(1), F(0); r = F.s; i = F.i; half = F(1,2)
        z = Jet(F, [z0, zero, zero, one]+[zero]*5); w = Jet(F, [w0, one]+[zero]*7)
        def side(z, i):                     # holomorphic data; for w use -i (complex conjugate)
            z2 = z*z; D = z2*z2 + z2*(F(2)*r) - 1
            if bug == "D": D = z2*z2 + z2*(F(2)*r) + 1
            P = [(z2*z-z)*i, z2*z+z, (z2*z2+1)*(half*i)]
            dP = [(z2*3-1)*i, z2*3+1, z2*z*(F(2)*i)]; dD = z2*z*4 + z*(F(4)*r)
            f = [p/D for p in P]; df = [(a*D-p*dD)/(D*D) for a, p in zip(dP, P)]
            return z2, D, f, df
        S.z2, S.D, S.f, S.df = side(z, i); S.w2, S.Db, S.fb, S.dfb = side(w, -i)
        S.c0 = half if c0 is None else c0
        S.X0 = [(a+b)*half for a, b in zip(S.f, S.fb)]                  # origin at the 'spine' point
        S.X = [S.X0[0], S.X0[1], S.X0[2]+S.c0]                          # inversion centre moved off the surface
        g = S.df[2]/(S.df[0]-S.df[1]*i); gb = S.dfb[2]/(S.dfb[0]+S.dfb[1]*i); m = g*gb+1
        S.n = [(g+gb)/m, (g-gb)*(-i)/m, (m-2)/m]
        S.lam2 = dot(S.df, S.dfb)*half                                  # ds^2 = lam2 |dz|^2
        S.K = -(g.dz()*gb.dw())*4/(S.lam2*m*m)
        S.g, S.gb = g, gb
        # log-growing direction u0 = Y.n : Y' = i(64/sqrt3) z^2 F'/D, integrated: Q/D^2 + n_i log(z-p_i)
        third = r*F(1,3); al2 = F(2)-r; ga2 = F(2)+r; k = F(64)*third*i
        S.logs = logs or [F.rnd() for _ in range(3)]
        def Yside(z2, D, df, i, k, z):
            dY = [a*z2*k/D for a in df]
            dL = [-(((z2-al2)).inv()*(F(2)-F(2)*third)), (z2+ga2).inv()*(i*(F(2)+F(2)*third)),
                  z*(F(2)*third)*((z2+ga2).inv()-(z2-al2).inv())]
            return dY, dL
        S.dY, S.dL = Yside(S.z2, S.D, S.df, i, k, z); S.dYb, S.dLb = Yside(S.w2, S.Db, S.dfb, -i, -k, w)
        S.zj, S.wj = z, w
    def lap(S, u): return u.dz().dw()*4/S.lam2                          # Laplacian of the soap-film surface
    def L(S, u): return S.lap(u) - S.K*u*2                              # stability (Jacobi) operator
    def Y(S, bug=None):
        """Re Y as a jet: value = free symbols (a constant only shifts u0 by b.n, and L(b.n)=0 is checked), derivatives exact"""
        F = S.F; h = F(1,2); out = []
        for a, b, t in zip(S.dY, S.dYb, S.logs):
            c = [F(0)]*9; c[0] = t; c[3] = h*a.c[0]; c[6] = h*h*a.c[3]; c[1] = h*b.c[0]; c[2] = h*h*b.c[1]
            out.append(Jet(F, c))
        return out
