"""Chooses the stretches of s. Ordinary floating point: a bad plan can only make check.py refuse."""
import sys, multiprocessing as mp, numpy as np
from surface import *
CS = [k/400 for k in range(401)]
def col(t):
    """for each s in CS the largest r with sum_{k>=1} |g_k| r^k <= .7 g_0, over a line of sample points"""
    f, i, m = t; best = np.full(len(CS), .06)
    for j in range(m):
        a = (-1 + (2*i+1)/m) if f in ('x+','y+') else (2*i+1)/(2*m)
        g = np.array([float(x.mid()) for x in integrand(f, arb(a), arb(-1 + (2*j+1)/m))[0].coeffs()])
        for n, c in enumerate(CS):
            G = abs(np.array([np.polyval([g[k]*BIN[k][l] for k in range(len(g)-1, l-1, -1)], c) for l in range(len(g))]))
            ok = lambda r: np.polyval(G[:0:-1], r)*r <= .7*G[0]
            while not ok(best[n]): best[n] *= .97
    return best
from math import comb
BIN = [[comb(k, l) for l in range(21)] for k in range(21)]
if __name__ == '__main__':
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    with mp.Pool() as P: B = np.min(P.map(col, [(f, i, m) for f in FACES for i in range(m)]), axis=0)
    R = lambda c: float(np.interp(c, CS, B))
    out = []; lo = 0.0
    def disc(c, h): r = R(c); return r, h <= .45*r
    # first disc is centred at 0, last at 1, the others in between
    h0 = .45*disc(0, 0)[0]; h1 = .45*disc(1, 0)[0]; out.append((0, h0, disc(0,0)[0])); lo = h0; end = 1 - h1
    while lo < end:
        h = .03
        while not disc(lo + h, h)[1]: h *= .97
        h = min(h, (end - lo)/2 + 1e-9); c = lo + h; out.append((c, h, disc(c, h)[0])); lo = c + h
    out.append((1, h1, disc(1, 0)[0]))
    q = 10**6                                      # whole numbers of millionths; h rounded up so that neighbours overlap
    with open('plan.txt', 'w') as f:
        for c, h, r in out: print(round(c*q), int(h*q) + 2, int(r*q), file=f)
    print(len(out), 'stretches')
