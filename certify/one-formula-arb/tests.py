"""Tests of the parts and of the verdict. usage: tests.py parts mid | parts ends | verdict"""
import sys, json, random, check
from flint import arb, acb, acb_poly, arb_poly, arb_series, ctx
import surface, model
from model import TM, PS, ZERO, W, D
from check import *
random.seed(5)
if sys.argv[1] == 'parts': check.setup(sys.argv[2])
def at(f, x, y):
    s = acb(0)
    for k, c in enumerate(f.p.coeffs()): s += c*x**(k % W)*y**(k // W)
    return s
def inside(f, x, y, v):                             # |v - polynomial(x,y)| <= e, up to the width of the balls
    return not (abs(v - at(f, x, y)) > f.e)
def pt(): 
    import cmath
    return acb(*[(lambda z: (z.real, z.imag))(cmath.rect(random.choice([1, 1, random.random()]), random.uniform(0, 6.3)))][0])
if sys.argv[1] == 'parts':
    bad = tot = 0
    for t in range(300):                            # products, inverse, square root of random models with a known function inside
        def rnd(c0=None):
            c = [arb(random.uniform(-1, 1))*arb(.3)**(k % W + k // W) if model.KEEP[k] else ZERO for k in range(W*(D+1))]
            if c0: c = [x*.3 for x in c]; c[0] = arb(c0)
            return TM(arb_poly(c), arb(0))
        f, g, h = rnd(), rnd(), rnd(random.uniform(1.5, 3))
        F = [f*g, f*g*h, 1/h, h.sqrt(), f*(1/h)*(1/h), (h*h).sqrt()]
        for _ in range(10):
            x, y = pt(), pt(); a, b, c = at(f, x, y), at(g, x, y), at(h, x, y)
            for m, v in zip(F, [a*b, a*b*c, 1/c, c.sqrt(), a/c/c, c]): tot += 1; bad += not inside(m, x, y, v)
    print('model arithmetic: %d comparisons, %d outside' % (tot, bad))
    # sup bound of a real cell against direct complex evaluation, with the same formulas in acb
    bad = tot = 0; worst = 0
    old = surface.positive; surface.positive = lambda v: old(v) if not isinstance(v, acb) else bool(v.real > 0)
    ap = surface.arb_poly
    for t in range(12):
        face = random.choice(surface.FACES); ha = hb = 1/64; a0 = random.randrange(1, 60)/64; b0 = random.randrange(-60, 60)/64
        gn = check.cell(face, arb(a0), arb(ha), arb(b0), arb(hb)); assert gn
        surface.arb_poly = acb_poly
        for _ in range(4):
            x, y = pt(), pt(); g, m = surface.integrand(face, a0 + ha*check.KAPPA*x, b0 + hb*check.KAPPA*y)
            for i in random.sample(range(len(PLAN)), 12):
                S = check.sup(gn, i)
                if S is None: continue
                c, r = DISCS[i]; s = c + r*pt(); G = g(s); f = abs(m(s)**2/(4*G**2*G.sqrt()))
                tot += 1; bad += bool(f > S); worst = max(worst, float((f/S).mid()))
        surface.arb_poly = ap
    print('bound on complex neighbourhoods: %d comparisons, %d above the bound; largest value/bound %.3f' % (tot, bad, worst))
    # quadrature error formula on 1/(x-p)^2 near its limit
    bad = 0; ratio = 0
    for t in range(200):
        import cmath; rho = float(check.RHO)
        w = cmath.rect(rho*random.uniform(1.0005, 1.3), random.uniform(0, 6.28)); p = (w + 1/w)/2; P = acb(p.real, p.imag)
        ex = -(1/(1 - P) - 1/(-1 - P))/2; q = sum(((v/(x - P)**2) for x, v in check.GAUSS), acb(0))/2
        B = max(abs(1/((cmath.rect(rho, a/200) + cmath.rect(1/rho, -a/200))/2 - p)**2) for a in range(1257))
        e = abs(ex - q); bd = check.QERR/2*B; bad += bool(e > bd); ratio = max(ratio, float((e/bd).mid()))
    print('quadrature error bound: 200 functions with a pole near the ellipse, %d above; largest error/bound %.1e' % (bad, ratio))
else:
    S = load(); quiet = lambda *a: None
    T = lambda name, ok: print('%-62s %s' % (name, 'refused, as it should be' if not ok else 'ACCEPTED'))
    print('the real data:', 'accepted' if verdict(S, quiet) else 'REFUSED')
    T('energy upside down', verdict([([-x for x in c], m) for c, m in S], quiet))
    T('constant energy', verdict([([c[0]] + [arb(0)]*(len(c)-1), m) for c, m in S], quiet))
    T('sup bound 10^6 times larger', verdict([(c, m*10**6) for c, m in S], quiet))
    for i in (0, 1, 9, len(S)//2, len(S)-1): T('slope of one stretch raised (stretch %d)' % i, verdict([([c[0], c[1] + 300*(j == i), c[2]*(1 if 0 < j < len(S)-1 or j != i else -1)] + c[3:], m) for j, (c, m) in enumerate(S)], quiet))
    P = list(PLAN)
    def with_plan(p, s): check.PLAN[:] = p; r = verdict(s, quiet); check.PLAN[:] = P; return r
    T('one stretch left out', with_plan(P[:20] + P[21:], S[:20] + S[21:])); T('last stretch left out', with_plan(P[:-1], S[:-1]))
    T('a gap of one millionth', with_plan(P[:20] + [(P[20][0], P[20][0] - P[19][0] - P[19][1] - 1, P[20][2])] + P[21:], S))
    T('stretch wider than its radius', with_plan(P[:20] + [(P[20][0], P[20][2] + 1, P[20][2])] + P[21:], S))
    # plain numerics, no error bound: W at 25 times against the power series
    import surface; W0 = []; mm = 8; pts = [k/24 for k in range(25)]; val = [arb(0)]*25; G8 = [arb.legendre_p_root(8, k, weight=True) for k in range(8)]
    for f in FACES:
        lo, hi = (-1, 1) if f in ('x+', 'y+') else (0, 1); ha = arb(hi - lo)/2/mm; hb = arb(1)/mm
        for i in range(mm):
            for j in range(mm):
                for x, w in G8:
                    for y, v in G8:
                        g, m = integrand(f, lo + ha*(2*i+1+x), -1 + hb*(2*j+1+y))
                        for k, s in enumerate(pts): q = g(arb(s)); val[k] += m(arb(s))**2/(2*q*q*q.sqrt())*w*v*ha*hb
    d = 0
    for k, s in enumerate(pts):
        i = min((i for i in range(len(P)) if abs(P[i][0]/Q - s) <= P[i][1]/Q), key=lambda i: abs(P[i][0]/Q - s))
        d = max(d, abs(float((arb_poly(S[i][0])(arb(s) - DISCS[i][0]) - val[k]).mid())))
    print('energy at 25 times, power series against plain numerics: largest difference %.1e' % d)
