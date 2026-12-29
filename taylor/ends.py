"""Part C: one-variable identities PROVED exactly (more exact points than the degree).  Part D: exact values at the four ends."""
from shape import *
F = ExF(); s, i, third = F.s, F.i, F.s*F(1,3); k = F(64)*third*i
def ev(p, z):
    r = F(0)
    for c in reversed(p): r = r*z+c
    return r
def mul(a, b, n=99):
    r = [F(0)]*min(n, len(a)+len(b)-1)
    for x, c in enumerate(a):
        for y, d in enumerate(b):
            if x+y < len(r): r[x+y] = r[x+y]+c*d
    return r
def der(p): return [F(j)*c for j, c in enumerate(p)][1:]
def sub(a, b): n = max(len(a), len(b)); a = a+[F(0)]*(n-len(a)); b = b+[F(0)]*(n-len(b)); return [x-y for x, y in zip(a, b)]
o = F(0); D = [F(-1), o, F(2)*s, o, F(1)]
P = [[o,-i,o,i], [o,F(1),o,F(1)], [i*F(1,2),o,o,o,i*F(1,2)]]
N = [sub(mul(der(p), D), mul(p, der(D))) for p in P]                 # F' = N/D^2
pts = [F(j) for j in range(-15, 16)]                                    # 31 exact points
deg = lambda p: max([j for j, c in enumerate(p) if not c.zero()], default=0)
d = 2*max(map(deg, N)); ok = all((lambda v: dot(v, v).zero())([ev(n, z) for n in N]) for z in pts)
print(f"C1 conformal N.N = 0: degree <= {d}, zero at {len(pts)} exact points -> {'PROVED' if ok and len(pts)>d else 'FAIL'}")
# C2: Y' = k z^2 F'/D = (Q/D^2)' + sum n_i/(z-p_i).  With a=z^2-al2, b=z^2+ga2 and ab = D
al2, ga2 = F(2)-s, F(2)+s; a = [-al2, o, F(1)]; b = [ga2, o, F(1)]
print("C2a D = (z^2-al2)(z^2+ga2):", all(c.zero() for c in sub(mul(a, b), D)))
Lg = [[-(F(2)-F(2)*third)*c for c in b], [i*(F(2)+F(2)*third)*c for c in a], mul([o, F(2)*third], sub(a, b))]   # log part = Lg/D
D2 = mul(D, D); D3 = mul(D2, D); Q = []
inv = [D[0].inv()]                                                       # power series 1/D
for m in range(1, 12): inv.append(-(D[0].inv())*sum((D[j]*inv[m-j] for j in range(1, min(m,4)+1)), o))
for n, lg in zip(N, Lg):
    rhs = sub(mul([o, o, k], n), mul(lg, D2))                            # = D^3 (Y' - logs')
    ser = mul(mul(mul(rhs, inv, 9), inv, 9), inv, 9); integ = [o]+[c*F(1, j+1) for j, c in enumerate(ser)]
    q = mul(D2, integ, 9); Q.append(q)
    diff = sub(sub(mul(der(q), D), mul([F(2)], mul(q, der(D)))), rhs)
    print("C2b coefficients all match:", all(c.zero() for c in diff), " Q =", {j: tuple(map(str, c.v)) for j, c in enumerate(q) if not c.zero()})

class A:                                                                 # exact numbers a + b t, t^2 = T  (t = position of an end)
    T = None
    def __init__(x, a, b=o): x.a, x.b = a, b
    def __add__(x, y): return A(x.a+y.a, x.b+y.b)
    def __sub__(x, y): return A(x.a-y.a, x.b-y.b)
    def __neg__(x): return A(-x.a, -x.b)
    def __mul__(x, y): return A(x.a*y.a+A.T*x.b*y.b, x.a*y.b+x.b*y.a)
    def inv(x): m = (x.a*x.a-A.T*x.b*x.b).inv(); return A(x.a*m, -x.b*m)
    def zero(x): return x.a.zero() and x.b.zero()
def conj_ex(c): p, q, r, t = c.v; return Ex(p, q, -r, -t)
def taylor(p, m):                                                       # coefficients of p(t+x) up to x^m
    out = []; f = F(1); q = p
    for j in range(m):
        v = A(o)
        for c in reversed(q or [o]): v = v*A(o, F(1))+A(c)
        out.append(v*A(f.inv())); q = der(q); f = f*F(j+1)
    return out
def smul(a, b): return [sum((a[x]*b[m-x] for x in range(m+1)), A(o)) for m in range(min(len(a), len(b)))]
def sinv(a):
    r = [a[0].inv()]
    for m in range(1, len(a)): r.append(-(r[0]*sum((a[j]*r[m-j] for j in range(1, m+1)), A(o))))
    return r
for name, T, sg in (("ends +-(sqrt6-sqrt2)/2", al2, F(1)), ("ends +-i(sqrt6+sqrt2)/2", -ga2, F(-1))):
    A.T = T; cj = lambda x: A(conj_ex(x.a), conj_ex(x.b)*sg)             # conjugate of t is +t or -t
    M = 6; E1 = sinv(taylor(D, M+1)[1:])                                 # D = x * (..)
    f = [smul(taylor(p, M), E1) for p in P]                              # F = f/x
    lead = [c[0] for c in f]; const = [c[1] for c in f]
    g = lead[2]*(lead[0]-lead[1]*A(i)).inv(); gb = cj(g); m = (g*gb+A(F(1))).inv()
    n = [(g+gb)*m, (g-gb)*A(-i)*m, (g*gb-A(F(1)))*m]
    dF = [[c[j]*A(F(j-1)) for j in range(M)] for c in f]                 # F' = dF/x^2, x^1 term is zero = no residue
    x2 = smul(taylor([o, o, k], M), E1)                                  # k z^2/D = x2/x
    Y = [smul(c, x2) for c in dF]; res = [c[2] for c in Y]              # Y' = Y/x^3
    lg = [smul(taylor(l, M), E1)[0] for l in Lg]
    h = sum(((c+cj(c))*v for c, v in zip(const, n)), A(o))
    print(f"D {name}: null leading term {dot(lead,lead).zero()}, nonzero size {not dot(lead,[cj(c) for c in lead]).zero()},"
          f" X.n = 0 at end {h.zero()}, residue of Y' = normal {all((a-b).zero() for a,b in zip(res,n))}, matches log part {all((a-b).zero() for a,b in zip(lg,n))},"
          f" n3 = {tuple(map(str,n[2].a.v))}, |A|^2/2 = {[tuple(map(str,(dot(lead,[cj(c) for c in lead])*A(F(1,2))).a.v))]}")
