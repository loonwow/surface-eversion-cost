"""Planted crease: the same check on a path whose surface loses its tangent plane at one point at s=1/2. It must be REFUSED near that point and accepted away from it."""
import surface, check; check.setup("mid")
from flint import arb
from model import PS, TM
# C1 is replaced on this face by C1 - a*w, with w chosen so that F_a = 0 at a=b=0, s=1/2
g0 = surface.maps('x+', arb(0), arb(0)); h = arb(1)/2; u = arb(3)/2*h
v = [(1 - h*h)*(g0[0][e].c[1] + u*g0[1][e].c[1] + u*u*g0[2][e].c[1] + u**3*g0[3][e].c[1]) + h**5*g0[4][e].c[1] for e in range(3)]
old = surface.maps
def maps(face, a, b):
    M = old(face, a, b)
    if face != 'x+': return M
    one, z = a*0 + 1, a*0; A = surface.J(a, one, z, z, z, z)
    M[1] = [M[1][e] - A*(v[e]*2/(arb(3)/2)/(1 - h*h)) for e in range(3)]        # C1 enters with (1-s^2)*(3/2)s, which is (1-h^2)*(3/2)*h at s=1/2; 2*h=1
    return M
surface.maps = maps
g, m = surface.integrand('x+', arb(0), arb(0)); print('area factor at the planted point, s=0.5:', float(abs(g(h)).mid()), ' s=0.4:', float(g(arb(2)/5).mid()))
def run(a0, b0, label, c):
    i = min(range(len(check.PLAN)), key=lambda i: abs(check.PLAN[i][0]/check.Q - c)); ha = hb = 1/16; d = 0
    while d < 14:
        gn = check.cell('x+', arb(a0), arb(ha), arb(b0), arb(hb)); S = gn and check.sup(gn, i)
        if S is not None: print('%-44s accepted at depth %d' % (label, d)); return
        ha /= 2; hb /= 2; a0 += ha if a0 < 0 else -ha; b0 += hb if b0 < 0 else -hb; d += 2
    print('%-44s refused down to cell size %.0e' % (label, ha))
run(0.02, 0.01, 'at the crease, stretch containing 0.5', .5)
run(0.02, 0.01, 'same place, stretch near s=0.1', .1)
