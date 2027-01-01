"""Second look at the flip with ball arithmetic (Arb through python-flint).  Written from the paper's formulas only.
  W(s) = D(s) + D(-s),  D = energy over the disc |z|<=1 (exact_checks.py), polar coordinates, half turn => 0<=theta<=pi, twice.
  Gauss-Legendre in r and theta, Chebyshev interpolation in s.  The errors are bounded from |density| <= M on a complex
  neighbourhood (balls.py).  The same bound shows that g = |P_x x P_y|^2 is not 0: no crease.  See METHOD.md.
  New against the version for the previous numbers: the numbers 1/3 and 2/3 in U1 (surface.py), and bounds for dW/ds (step 8 of METHOD.md).
usage: check.py [processes] [fraction of the disc, for a trial]"""
import sys, time, random
from multiprocessing import Pool
from flint import arb, arb_poly, arb_series, ctx
from balls import *
ctx.prec = 64
k = lambda a, b=1: arb(3).sqrt() if a == 'r3' else arb(a)/b
NN = (4, 5, 7, 9); KAP = arb(2);     RHO = KAP + (KAP**2 - 1).sqrt()              # space: Gauss points, ellipse
NS = 26; KS = arb(8)/5                                        # time: nodes, ellipse
# stretches [a/64, b/64] of |s|, for chart 1 = P(1,s) and chart 2 = P(s,1)
ST = {1: [(a,a+2) for a in range(0,64,2)], 2: [(a,a+2) for a in range(0,8,2)] + [(a,a+1) for a in range(8,40)] + [(a,a+2) for a in range(40,64,2)]}
def half(c, j): a, b = ST[c][j]; return arb(b-a)/128
def center(c, j): a, b = ST[c][j]; return arb(a+b)/128
RHOS = KS + (KS**2 - 1).sqrt()
ORD = 16; RZ = (arb(3)/50, arb(1)/25); HZ = (arb(1)/64, arb(1)/128)             # Taylor order; radius and range at s = 0 of chart 1, chart 2
TOL = arb(2)/10**5                                                  # allowed error per unit of area
GX = {N: [arb.legendre_p_root(N, i, weight=True) for i in range(N)] for N in NN}
TS = [(arb.pi()*(2*i+1)/(2*NS)).cos() for i in range(NS)]
S1 = (1/RHOS)*(1 + 1/RHOS)/(1 - 1/RHOS)**3                                          # sum of k^2 rho^-k, k >= 1
S2 = S1 - sum((arb(l*l)*RHOS**(-l) for l in range(1, NS)), arb(0))                   # the same, k >= NS
DQ = 2*S1; DI = 4*S2                                                  # error of d/dx of the interpolant: DQ*q + DI*full
QERR = {N: 16*2*RHO**(-2*N)*RHO/(RHO-1) for N in NN}; IERR = 4*RHOS**(-NS)*RHOS/(RHOS-1)
# jobs: (0,0,1), (0,1,1) = the Taylor series at s = 0 of chart 1 and chart 2, for |s| <= HZ;  (chart, stretch, sign)
chart = lambda J: J[0] or 1 + J[1]
JOBS = [(0,0,1), (0,1,1)] + [(c,j,g) for c in (1,2) for j in range(len(ST[c])) for g in (1,-1)]
def tol(c, j):
    """strict close to s = 0, where W is close to 16 pi; loose where there is room"""
    return TOL*(100 if c == 0 else 1000 if c == 2 else 1 if j < 3 else 50)
def told(c, j):
    """allowed error of dW/ds per unit of area"""
    return arb(1)/100 if c == 1 and j < 3 else arb(1)/10 if c == 1 else arb(1)/50 if j == 0 else arb(1)/4
def split(p):
    r, hr, t, ht = p
    return [(r+a*hr/2, hr/2, t+b*ht/2, ht/2) for a in (1,-1) for b in (1,-1)]
def work(ip):
    p0 = ALL[ip]
    sums = {}; errs = {}; cnt = 0; todo = [(p0, JOBS, 0)]
    while todo:
        p, jobs, depth = todo.pop()
        if depth > 9: raise RuntimeError("no success at %s" % (p,))
        r0, hr, t0, ht = p; c0, s0 = t0.cos(), t0.sin()
        R = (KAP*hr + r0*ht).max(hr*(KAP*ht).exp() + r0*((KAP*ht).exp() - 1)).abs_upper()
        try: MG = patch_mg(r0*c0, r0*s0, R, k, {chart(J) for J in jobs})
        except Fail: todo += [(q, jobs, depth+1) for q in split(p)]; continue
        good = []; bad = []; area = 4*hr*ht*r0
        for J in jobs:
            c, j, sg = J
            try: M = density_bound(MG[chart(J)], sg*center(c,j) if c else arb(0), KS*half(c,j) if c else RZ[j])
            except Fail: bad.append(J); continue
            full = (4*hr*ht*(r0 + hr)*M).abs_upper()                           # integral of |density|, complex s
            for N in NN:
                q = (QERR[N]*M*(r0 + KAP*hr)*hr*ht).abs_upper()                # quadrature
                e = q + IERR*full if c else q/RZ[j]**2
                if e < tol(c,j)*area and (not c or (DQ*q + DI*full)/half(c,j) < told(c,j)*area): good.append((J, q, full, e, N)); break
            else: bad.append(J)
        if bad: todo += [(q, bad, depth+1) for q in split(p)]
        if not good: continue
        cnt += len(good)
        for J, q, full, e, _ in good:
            a = errs.setdefault(J, [arb(0), arb(0)]); a[0] += q; a[1] += full
        for N in {g[4] for g in good}:
          part = [g[0] for g in good if g[4] == N]; need = {chart(J) for J in part}
          for xa, wa in GX[N]:
            r = r0 + hr*xa
            for xb, wb in GX[N]:
                t = t0 + ht*xb; w = wa*wb*hr*ht*r/4
                V = pieces(r*t.cos(), r*t.sin(), k, arb(1)); mgs = {}
                for c in need:
                    o = (0,1,2,3) if c != 2 else (3,2,1,0)
                    mgs[c] = mg([[arb_poly([V[q][i].c[jj] for q in o]) for i in range(3)] for jj in range(6)])
                for J in part:
                    m, g = mgs[chart(J)]
                    if J[0] == 0:
                        ctx.cap = ORD
                        a = arb_series(m.coeffs(), ORD); b = arb_series(g.coeffs(), ORD)
                        f = a*a/(b*b*b.sqrt()); v = [f[i]*w for i in range(ORD)]
                    else:
                        c, j, sg = J; v = []
                        for x in TS:
                            s = sg*(center(c,j) + half(c,j)*x); a = m(s); b = g(s); v.append(w*a*a/(b*b*b.sqrt()))
                    if J in sums: sums[J] = [x+y for x, y in zip(sums[J], v)]
                    else: sums[J] = v
    return {J: ([(x.mid().str(25, radius=False), x.rad().str(5, radius=False)) for x in sums[J]],
                [x.abs_upper().str(8, radius=False) for x in errs[J]]) for J in sums}, cnt
def one(i):
    d, c = work(i); return i, [[list(J), x] for J, x in d.items()], c
def patches():
    out = []; n = 32; pi = arb.pi()
    for i in range(n):
        m = max(1, -(-314159*(i+1)//100000))                          # about square
        for j in range(m): out.append((arb(2*i+1)/(2*n), arb(1)/(2*n), pi*(2*j+1)/(2*m), pi/(2*m)))
    return out
ALL = patches()
def ball(p): return arb(p[0], arb(p[1])*arb("1.001") + arb("1e-22"))
def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 4; frac = float(sys.argv[2]) if len(sys.argv) > 2 else 1
    P = list(range(len(ALL))); random.seed(0); random.shuffle(P); P = P[:max(1, int(len(P)*frac))]
    t = time.time(); S = {}; E = {}; n = 0
    import json, os
    f = "blocks.jsonl"; done = {}                                        # finished blocks are kept, so a stopped run can go on
    if os.path.exists(f):
        for l in open(f): i, d, c = json.loads(l); done[i] = (d, c)
    todo = [i for i in P if i not in done]
    with Pool(procs) as pool, open(f, "a") as out:
        for i, (b, d, c) in enumerate(pool.imap_unordered(one, todo)):
            done[b] = (d, c); out.write(json.dumps([b, d, c]) + "\n"); out.flush()
            if i % 40 == 0: print("block", i, "of", len(todo), "%.0fs" % (time.time()-t), flush=True)
    assert sorted(done) == sorted(P); seen = len(done)
    for i in sorted(done):
        d, c = done[i]; n += c
        for J, (v, e) in d:
            J = tuple(J)
            v = [ball(x) for x in v]; e = [arb(x)*arb("1.00001") for x in e]
            S[J] = [a+b for a, b in zip(S[J], v)] if J in S else v; E[J] = [a+b for a, b in zip(E[J], e)] if J in E else e
    print("accepted (patch, stretch) pairs:", n, " seconds: %.0f" % (time.time()-t))
    if frac < 1: return
    json.dump([[list(J), [(x.mid().str(25, radius=False), x.rad().str(5, radius=False)) for x in S[J]], [x.abs_upper().str(8, radius=False) for x in E[J]]] for J in S], open("sums.json", "w"))
    print("no crease: every pair was accepted in", seen, "of", len(ALL), "blocks, so g > 0 for all s and all points")
    report(S, E)
def load(f):
    import json
    d = json.load(open(f))
    return {tuple(J): [ball(x) for x in s] for J, s, e in d}, {tuple(J): [arb(x)*arb("1.00001") for x in e] for J, s, e in d}
def report(S, E):
    ctx.prec = 128; pi = arb.pi(); ok = True; down = True
    # a) around 0: D(s) = sum w_k s^k ; half turn doubles; W(s) = 2 * even part.  Chart 1, then chart 2 (the round end, s here is 1/s)
    for ch in (1,2):
        J = (0,ch-1,1); q, full = E[J]; h = HZ[ch-1]; rz = RZ[ch-1]
        w = [4*(S[J][i] + arb(0, (q/rz**i).abs_upper())) for i in range(0, ORD, 2)]
        sq = arb(h**2/2, h**2/2)                                         # all s^2 with |s| <= h
        x = h/rz; tail = 4*full/rz**2 * x**(ORD-2)/(1-x**2); taild = 4*full/rz**2 * x**(ORD-2)*(ORD/(1-x**2) + 2*x**2/(1-x**2)**2)
        X = sum((w[i]*sq**(i-1) for i in range(1, ORD//2)), arb(0)) + arb(0, tail.abs_upper())
        Y = sum((2*i*w[i]*sq**(i-1) for i in range(1, ORD//2)), arb(0)) + arb(0, taild.abs_upper())
        if ch == 1:
            print("W(0)/pi =", (w[0]/pi).str(12), " contains 16:", (w[0]/pi).contains(arb(16)))
            print("W''(0)/pi =", (2*w[1]/pi).str(10)); print("(W(s)-16pi)/(pi s^2) for 0<|s|<=1/64 lies in", (X/pi).str(8), " negative:", X < 0)
            print("W'(s)/(pi s) for 0<|s|<=1/64 lies in", (Y/pi).str(8), " negative:", Y < 0)
            ok = bool(X < 0) and bool((w[0]/pi).contains(arb(16))); down = bool(Y < 0)
        else:
            print("round end, t = 1/s: W/pi at t=0 =", (w[0]/pi).str(12), " contains 4:", (w[0]/pi).contains(arb(4)))
            print("(W-4pi)/(pi t^2) for 0<|t|<=1/128 lies in", (X/pi).str(8)); print("dW/dt/(pi t) for 0<|t|<=1/128 lies in", (Y/pi).str(8), " positive:", Y > 0)
            down &= bool(Y > 0)
    # b) the other stretches
    for c in (1,2):
        for j in range(len(ST[c])):
            v = [2*(a+b) for a, b in zip(S[(c,j,1)], S[(c,j,-1)])]; q, full = [2*(a+b) for a, b in zip(E[(c,j,1)], E[(c,j,-1)])]
            e = q + IERR*full; de = DQ*q + DI*full
            # coefficients of the interpolating polynomial in the Chebyshev basis, then Clenshaw on small pieces
            th = [arb.pi()*(2*i+1)/(2*NS) for i in range(NS)]
            a = [sum((v[i]*(l*th[i]).cos() for i in range(NS)), arb(0))*(1 if l == 0 else 2)/NS for l in range(NS)]
            der = sum((abs(a[l])*l*l for l in range(NS)), arb(0)).abs_upper(); hi = None; L = 2000
            der2 = sum((abs(a[l])*(l*l*(l*l-1))/3 for l in range(NS)), arb(0)).abs_upper(); dlo = dhi = None
            for i in range(L):
                x = arb(2*i+1-L)/L
                if j == 0 and not (x + arb(1)/L > (0 if c == 1 else -arb(1)/2)): continue     # s <= HZ is done in a)
                T = [arb(1), x]; U = [arb(1), 2*x]
                for l in range(2, NS): T.append(2*x*T[-1] - T[-2]); U.append(2*x*U[-1] - U[-2])
                val = sum((p*y for p, y in zip(a, T)), arb(0)) + arb(0, (der/L + e).abs_upper())
                u = (val/pi).abs_upper(); hi = u if hi is None else hi.max(u)
                d = (sum((l*a[l]*U[l-1] for l in range(1, NS)), arb(0)) + arb(0, (der2/L + de).abs_upper()))/half(c,j)/pi
                lo1, hi1 = d.lower(), d.upper(); dlo = lo1 if dlo is None else dlo.min(lo1); dhi = hi1 if dhi is None else dhi.max(hi1)
            good = bool(hi < 16); ok &= good; mono = bool(dhi < 0) if c == 1 else bool(dlo > 0); down &= mono
            print("P(1,s)" if c == 1 else "P(s,1)", "s in [%s/64, %s/64]" % ((1 if j == 0 and c == 1 else 0.5 if j == 0 else ST[c][j][0]), ST[c][j][1]), " W/pi <=", hi.str(8, radius=False), " err/pi", (e/pi).str(2, radius=False), " below 16:", good,
                  " dW/ds/pi in [%s, %s]" % (dlo.str(5, radius=False), dhi.str(5, radius=False)), " err", (de/half(c,j)/pi).str(2, radius=False), " downhill:", mono, flush=True)
    print("RESULT 1:", "no crease, and W < 16 pi for every s except s = 0" if ok else "NOT SHOWN")
    print("RESULT 2:", "W'(s) < 0 for every s > 0: the energy falls all the way from 16 pi to 4 pi" if down else "falling all the way NOT SHOWN")
if __name__ == "__main__":
    if sys.argv[1:2] == ["report"]: report(*load("sums.json"))     # the last step alone, from the saved sums
    else: main()
