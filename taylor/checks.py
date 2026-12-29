"""Filter then exact proof.  usage: python3 checks.py        (prime clocks)
       python3 checks.py exact  (exact points);  ends.py does parts C and D
Part A: fast filter - every identity at random points on several prime clocks, plus deliberately wrong versions.
Part B: the same identities at random exact points of Q(sqrt3,i).
Part C: one-variable identities proved exactly (degree+1 points, or all coefficients compared).
Part D: exact values at the four ends."""
import random, sys, time
from fractions import Fraction as Fr
from shape import *
random.seed(20261229)

def identities(S):
    F = S.F; X, X0, n = S.X, S.X0, S.n; r2 = dot(X, X); h = dot(X, n); Y = S.Y(); u0 = dot(Y, n)
    d = lambda v, a: [getattr(t, "d"+a)() for t in v]
    b = [F(2), F(-3), F(5)]; bX = X[0]*b[0]+X[1]*b[1]+X[2]*b[2]; bn = n[0]*b[0]+n[1]*b[1]+n[2]*b[2]
    # bending energy equation of the turned-inside-out shape
    Psi = [t/r2 for t in X]; nP = [t - x*h*2/r2 for t, x in zip(n, X)]; lamP = S.lam2/(r2*r2)
    lapP = lambda u: u.dz().dw()*4/lamP
    H = dot([lapP(t) for t in Psi], nP)*F(1,2); gap = -S.K*r2*r2        # H^2 - K of the new shape
    Hzz = dot([t.dz().dz() for t in Psi], nP); Hww = dot([t.dw().dw() for t in Psi], nP)
    out = {
     "surface is conformal (F'.F' = 0)": dot(S.df, S.df),
     "normal has length 1": dot(n, n)-1,
     "normal is perpendicular to surface": dot(n, d(X, "z")),
     "soap film: no mean curvature": dot([S.lap(t) for t in X], n),
     "gap formula H^2-K": Hzz*Hww*4/(lamP*lamP)-gap,
     "mean curvature of halfway shape = 2 X.n": H - h*2,
     "FIRST ORDER ZERO: lap H + 2H(H^2-K) = 0": lapP(H)+H*gap*2,
     "translations: L(b.n) = 0": S.L(bn),
     "scaling: L(X.n) = 0": S.L(h),
     "uniform push: L|X|^2 = 4 - 2K|X|^2": S.L(r2)-4+S.K*r2*2,
     "Mobius moves: L(|X|^2 b.n - 2(b.X)(X.n)) = 4 b.n": S.L(r2*bn-bX*h*2)-bn*4,
     "DOWNHILL: L u0 = 0": S.L(u0)}
    logpart = [Jet(F, [F(0), f.c[0]*F(1,2), f.c[1]*F(1,4), e.c[0]*F(1,2), F(0), F(0), e.c[3]*F(1,4), F(0), F(0)]) for e, f in zip(S.dL, S.dLb)]
    wrong = {                                                          # plausible mistakes
     "sign of K term": S.lap(u0)+S.K*u0*2,
     "u0 keeping only its log part": S.L(dot(logpart, n)),
     "factor 2 instead of 4 in L|X|^2": S.L(r2)-2+S.K*r2*2,
     "mean curvature = -2 X.n (my own first guess)": H + h*2,
     "first order with wrong factor": lapP(H)+H*gap,
     "|X|^2 also a Jacobi field": S.L(r2)}
    return out, wrong

def point(F, bug=None):
    while True:
        try:
            z0, w0 = F.rnd(), F.rnd(); return identities(Shape(F, z0, w0, bug=bug))
        except ZeroDivisionError: continue

if __name__ == "__main__":
    t0 = time.time()
    for F, N in ([(ExF(), 12)] if sys.argv[1:] == ["exact"] else [(Fq(p), 40) for p in (5, 7, 11, 13, 101, 10007)]):
        good, bad, bug, badv = {}, {}, {}, {}
        for _ in range(N):
            o, wr = point(F)
            for k, j in o.items(): good[k] = good.get(k, 0)+j.c[0].zero()
            for k, j in wr.items():
                bad[k] = bad.get(k, 0)+(not j.c[0].zero())
            b, _ = point(F, "D")
            for k, j in b.items(): bug[k] = bug.get(k, 0)+(not j.c[0].zero())
        print(f"\n== {F.name}: {N} random points; true identities holding at every point: {sum(v==N for v in good.values())}/{len(good)}")
        for k, v in good.items():
            if v != N: print("   FAILS:", k, f"{N-v}/{N}")
        print("   wrong formulas, points that expose each:", {k: f"{v}/{N}" for k, v in bad.items()})
        print("   shape with one wrong sign (D has +1):", {k: v for k, v in bug.items() if v})
    print(f"{time.time()-t0:.0f}s")
