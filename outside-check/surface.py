"""The flip of the draft paper, equations (flip) and (U) and Lemma 3.1, typed in from the paper alone.
Everything works for any number type with + - * and 1/x: numpy floats, flint.arb, flint.acb, sympy.
Chart: z = x+iy, |z| <= 1 (half of the sphere).  The other half is the same surface at -s."""

class Jet:
    """value and derivatives  (1, x, y, xx, xy, yy)  of a function of (x,y)"""
    __slots__ = ("c",)
    def __init__(self, c): self.c = c
    def __add__(p, q):
        if isinstance(q, Jet): return Jet([a + b for a, b in zip(p.c, q.c)])
        return Jet([p.c[0] + q] + p.c[1:])
    __radd__ = __add__
    def __neg__(p): return Jet([-a for a in p.c])
    def __sub__(p, q): return p + (-q)
    def __rsub__(p, q): return (-p) + q
    def __mul__(p, q):
        if not isinstance(q, Jet): return Jet([a * q for a in p.c])
        a, ax, ay, axx, axy, ayy = p.c; b, bx, by, bxx, bxy, byy = q.c
        return Jet([a*b, ax*b + a*bx, ay*b + a*by, axx*b + 2*(ax*bx) + a*bxx,
                    axy*b + ax*by + ay*bx + a*bxy, ayy*b + 2*(ay*by) + a*byy])
    __rmul__ = __mul__
    def inv(p):
        a, ax, ay, axx, axy, ayy = p.c
        i = 1 / a; i2 = i*i; i3 = 2*(i2*i)
        return Jet([i, -ax*i2, -ay*i2, ax*ax*i3 - axx*i2, ax*ay*i3 - axy*i2, ay*ay*i3 - ayy*i2])

def cmul(p, q): return (p[0]*q[0] - p[1]*q[1], p[0]*q[1] + p[1]*q[0])
def re_bar(p, q): return p[0]*q[0] + p[1]*q[1]          # Re(p * conj q)

def pieces(x, y, k, one=1):
    """Psi, U1, U2, U3 as triples of Jets at (x,y).  k(a,b) makes the number a/b; sqrt3 = k('r3')."""
    zero = one*0
    X = Jet([x, one, zero, zero, zero, zero]); Y = Jet([y, zero, one, zero, zero, zero])
    r3 = k('r3'); z = (X, Y); z2 = cmul(z, z); z3 = cmul(z2, z); z4 = cmul(z2, z2)
    D  = (z4[0] + 2*r3*z2[0] - 1, z4[1] + 2*r3*z2[1])
    Ds = (z4[0] - 2*r3*z2[0] - 1, z4[1] - 2*r3*z2[1])
    d = (z3[0] - z[0], z3[1] - z[1])
    N1 = (-d[1], d[0]); N2 = (z3[0] + z[0], z3[1] + z[1])
    N3 = (z4[1]*k(-1,2), (z4[0] + 1)*k(1,2))
    DD = re_bar(D, D)
    A = [re_bar(N1, D), re_bar(N2, D), re_bar(N3, D) + k(3,16)*DD]
    C = (k(1,2)*(re_bar(N1,N1) + re_bar(N2,N2) + re_bar(N3,N3)) - k(1,8)*re_bar(Ds, D)
         + k(3,8)*re_bar(N3, D) + k(9,256)*DD)
    iC = C.inv(); Psi = [a*iC for a in A]
    q = (1 + X*X + Y*Y).inv()
    a = 2*(X*q); b = 2*(Y*q); h = 2*q - 1                # the point (a,b,h) of the sphere
    r2 = a*a + b*b
    U1 = [(7 - 5*r2)*a + k(1,3)*(a*(a*a - 3*(b*b))), (5*r2 - 7)*b + k(1,3)*(b*(3*(a*a) - b*b)), 4*h - k(4,3)*(a*b)]
    U2 = [-3*(b*h), -3*(a*h), -5*r2]
    U3 = [b, a, -h]
    return Psi, U1, U2, U3, (DD, A, C)

def dot(p, q): return p[0]*q[0] + p[1]*q[1] + p[2]*q[2]
def cross(p, q): return [p[1]*q[2]-p[2]*q[1], p[2]*q[0]-p[0]*q[2], p[0]*q[1]-p[1]*q[0]]

def combine(S, u, v):
    """derivatives [1,x,y,xx,xy,yy] of P(u,v) = u^3 Psi + u^2 v U1 + u v^2 U2 + v^3 U3, as 3-vectors"""
    w = (u*u*u, u*u*v, u*v*v, v*v*v)
    return [[w[0]*S[0][i].c[j] + w[1]*S[1][i].c[j] + w[2]*S[2][i].c[j] + w[3]*S[3][i].c[j]
             for i in range(3)] for j in range(6)]

def mg(P):
    """g = |P_x x P_y|^2 and m with  H^2 dA = m^2 / (4 g^(5/2)) dx dy"""
    _, Px, Py, Pxx, Pxy, Pyy = P
    n = cross(Px, Py); g = dot(n, n)
    return dot(Px,Px)*dot(Pyy,n) - 2*(dot(Px,Py)*dot(Pxy,n)) + dot(Py,Py)*dot(Pxx,n), g
