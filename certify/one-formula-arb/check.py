"""Third check: Gauss quadrature with proved error, power series in s, all in Arb balls (python-flint). See README.md for the proof.
usage: check.py mid | ends     integrate over the inner stretches | over the first and last one, writes out/mid.json | out/ends.json
       check.py verdict        reads both and decides"""
import sys, os, json, time, multiprocessing as mp
from math import comb
from flint import arb, fmpz, arb_poly, arb_series, ctx
from surface import integrand, FACES, Refused, HERE
from model import TM, Bad, ZERO, W as KW, up
SETTINGS = {'mid': (24, 10, arb(5)/2), 'ends': (36, 16, arb(2))}   # the ends need W'', so more terms and more points
def setup(mode):
    """N: powers of (s-c) kept. n: Gauss points per direction. RHO: size of the Bernstein ellipse, which lies in the disc of radius KAPPA.
    QERR: quadrature error for a mean value over a cell, as a multiple of sup|f|."""
    global N, n, RHO, KAPPA, QERR, GAUSS
    N, n, RHO = SETTINGS[mode]; ctx.cap = N
    KAPPA = (RHO + 1/RHO)/2; QERR = 2*4*RHO**(1 - 2*n)/(RHO - 1)
    GAUSS = [arb.legendre_p_root(n, k, weight=True) for k in range(n)]
def mode(i): return 'ends' if i in (0, len(PLAN) - 1) else 'mid'
GOAL = arb(10)**-7                                  # split a cell until its own quadrature error is below this
MAXDEPTH = 24
Q = 10**6
PLAN = [tuple(map(int, l.split())) for l in open(os.path.join(HERE, 'plan.txt'))]
DISCS = [(arb(c)/Q, arb(r)/Q) for c, h, r in PLAN]
SH = [arb_poly([c, 1]) for c, r in DISCS]
POWC = [[c**k for k in range(26)] for c, r in DISCS]; POWR = [[r**k for k in range(40)] for c, r in DISCS]

def shift(P, i):
    """coefficients in t of P(c+t), as TMs"""
    out = []
    for k in range(len(P)):
        t = P[k]
        for m in range(k + 1, len(P)): t = t + P[m]*(comb(m, k)*POWC[i][m-k])
        out.append(t)
    return out

def sup(gn, i):
    """bound for |H^2 dA| for all (x,y) in the polydisc and all complex s with |s-c|<=r; None if Re g>0 is not certain"""
    G = shift(gn[0].c, i); pr = POWR[i]
    lo = G[0].p[0] - G[0].rest() - sum((x.norm()*pr[k] for k, x in enumerate(G) if k), ZERO)
    if not lo > 0: return None
    top = sum((x.norm()*pr[k] for k, x in enumerate(shift(gn[1].c, i))), ZERO)
    return up(top**2/(4*lo**2*lo.sqrt()))

def cell(face, a0, ha, b0, hb):
    A = TM(arb_poly([a0, ha*KAPPA])); B = TM(arb_poly([b0] + [0]*(KW - 1) + [hb*KAPPA]))
    try: return integrand(face, A, B)
    except (Refused, Bad): return None

def gauss(face, a0, ha, b0, hb, todo, acc):
    for x, wx in GAUSS:
        for y, wy in GAUSS:
            g, m = integrand(face, a0 + ha*x, b0 + hb*y); w = wx*wy*ha*hb*2        # 2: the other half of the sphere
            for i in todo:
                q = arb_series(g(SH[i])); z = arb_series(m(SH[i]))
                f = z*z*q.rsqrt()/(q*q)
                acc[i] = acc[i] + f*(w/4)

def work(task):
    """one starting cell: returns, for every stretch, (coefficients of W, integral of sup|f|, number of cells)"""
    face, a0, ha, b0, hb = task
    acc = [arb_series([0]) for _ in PLAN]; M = [ZERO]*len(PLAN); cnt = [0]*len(PLAN)
    stack = [(a0, ha, b0, hb, list(STRETCHES), 0)]
    while stack:
        a, ha, b, hb, todo, d = stack.pop()
        gn = cell(face, arb(a), arb(ha), arb(b), arb(hb)); ok = []; rest = []
        for i in todo:
            S = gn and sup(gn, i)
            if S is not None and S*QERR*8*arb(ha)*arb(hb) < GOAL: ok.append(i); M[i] += up(S*8*arb(ha)*arb(hb)); cnt[i] += 1
            else: rest.append(i)
        if ok: gauss(face, arb(a), arb(ha), arb(b), arb(hb), ok, acc)
        if rest:
            if d >= MAXDEPTH: raise RuntimeError('REFUSED: cell %s %s %s, stretches %s' % (face, a, b, rest))
            if ha >= hb: stack += [(a - ha/2, ha/2, b, hb, rest, d+1), (a + ha/2, ha/2, b, hb, rest, d+1)]
            else: stack += [(a, ha, b - hb/2, hb/2, rest, d+1), (a, ha, b + hb/2, hb/2, rest, d+1)]
    pack = lambda x: [[int(v) for v in x.mid().man_exp()], [int(v) for v in up(arb(x.rad())).man_exp()]]
    def co(s): c = s.coeffs(); return c + [ZERO]*(N - len(c))
    return [([pack(x) for x in co(acc[i])], pack(up(M[i])), cnt[i]) for i in STRETCHES]

def tasks(m):
    """the four faces in m*m starting cells each; numbers are dyadic, so exact"""
    out = []
    for f in FACES:
        ha = (1.0 if f in ('x+', 'y+') else 0.5)/m; lo = -1.0 if f in ('x+', 'y+') else 0.0; hb = 1.0/m
        out += [(f, lo + ha*(2*i+1), ha, -1 + hb*(2*j+1), hb) for i in range(m) for j in range(m)]
    return out

def unpack(p):
    e = lambda q: arb(fmpz(q[0]))*arb(2)**q[1]
    return e(p[0]) + arb(0, 1)*e(p[1])

def load():
    A, B = [json.load(open(os.path.join(HERE, 'out/%s.json' % m))) for m in ('mid', 'ends')]
    assert len(B) == 2 and len(A) == len(PLAN) - 2
    return [([unpack(x) for x in c], up(unpack(m))) for c, m, z in B[:1] + A + B[1:]]

def verdict(S, say=print):
    """S[i] = (coefficients, integral of sup|f|); True if everything holds"""
    good = True; reach = 0
    for i, (c, h, r) in enumerate(PLAN):
        setup(mode(i)); co, M = S[i]; R = arb(r)/Q; H = arb(h)/Q; q = H/R; last = i == len(PLAN) - 1
        ok = 0 < h < r and len(co) == N and (c == 0 if i == 0 else c - h <= reach) and (not last or c == Q)
        reach = c + h
        co = [x + arb(0, 1)*(QERR*M/R**k) for k, x in enumerate(co)]                 # quadrature error of each coefficient
        order = 2 if i == 0 or last else 1                                          # W'' next to s=0 and s=1, W' elsewhere
        # derivative of the omitted terms: sum_{k>=N} k^order M h^(k-order)/r^k, geometric with ratio q*((N+1)/N)^order
        tail = arb(N)**order*M*q**N/H**order/(1 - q*(arb(N+1)/N)**order)
        P = arb_poly(co)
        for _ in range(order): P = P.derivative()
        worst = None
        pieces = 64
        for j in range(pieces):
            if i == 0 and j < pieces//2 or last and j >= pieces//2: continue        # only 0<=s<=1 matters
            v = P(H*(arb(2*j + 1 - pieces) + arb(0, 1))/pieces) + arb(0, 1)*tail
            v = -v if last else v
            if not v < 0: ok = False
            worst = v if worst is None or v.mid() + v.rad() > worst.mid() + worst.rad() else worst
        name = "W'' <=" if i == 0 else "W'' >=" if last else "W'  <="
        b = float((worst.mid() + worst.rad()))
        say('s in [%.6f, %.6f]  %s %11.4f   %s' % (max(0, c-h)/Q, min(Q, c+h)/Q, name, -b if last else b, 'ok' if ok else 'FAILED'))
        good = good and ok
    return good and reach >= Q

if __name__ == '__main__':
    what = sys.argv[1]
    if what in SETTINGS:
        setup(what); STRETCHES = [i for i in range(len(PLAN)) if mode(i) == what]
        t = time.time(); T = tasks(4 if what == 'mid' else 8); tot = None; k = 0
        with mp.Pool() as P:
            for res in P.imap_unordered(work, T):
                k += 1; print('%d/%d  %.0f s  cells %d' % (k, len(T), time.time() - t, sum(x[2] for x in res)), flush=True)
                res = [([unpack(x) for x in c], unpack(m), z) for c, m, z in res]
                tot = res if tot is None else [([x + y for x, y in zip(a[0], b[0])], a[1] + b[1], a[2] + b[2]) for a, b in zip(tot, res)]
        pack = lambda x: [[int(v) for v in x.mid().man_exp()], [int(v) for v in up(arb(x.rad())).man_exp()]]
        json.dump([[[pack(x) for x in c], pack(up(m)), z] for c, m, z in tot], open(os.path.join(HERE, 'out/%s.json' % what), 'w'))
        print('done, %.0f s' % (time.time() - t))
    else:
        S = load(); ends = [((S[i][0][0] + arb(0, 1)*(setup('ends') or QERR*S[i][1]))/arb.pi()).str(12) for i in (0, -1)]
        print('W(0)/pi =', ends[0], '  W(1)/pi =', ends[1], '  (cross-check, not used)')
        good = verdict(S)
        print('immersion for 0<=s<=1 and energy falling for 0<s<1:', 'CERTIFIED' if good else 'NOT CERTIFIED')
        sys.exit(0 if good else 1)
