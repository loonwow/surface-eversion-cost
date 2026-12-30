"""Compares with the Rust program: its enclosures of W at the times it used must overlap the ones from the power series here."""
import re, sys
import check
from check import *
S = load(); n = bad = 0; far = 0; seen = set(); path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '../one-formula/out/main.txt')
for l in open(path):
    if ' NODES ' not in l: continue
    t = l.split(); k = t.index('NODES'); c = int(t[k+1]); v = list(map(int, t[k+2:k+2+3*c])); seen.add(c)
    for a, lo, hi in zip(v[::3], v[1::3], v[2::3]):
        s = abs(arb(a)/2**26); x = float(s.mid())
        if x > 1: continue
        i = min(range(len(PLAN)), key=lambda i: abs(PLAN[i][0]/Q - x)/PLAN[i][1]); co, M = S[i]; setup(mode(i)); c0, r = DISCS[i]; d = s - c0
        w = arb_poly([z + arb(0, 1)*(check.QERR*M/r**j) for j, z in enumerate(co)])(d) + arb(0, 1)*(M*(abs(d)/r)**check.N/(1 - abs(d)/r))
        o = (arb(lo) + arb(hi))/2/arb(2)**60 + arb(0, 1)*(arb(hi) - arb(lo))/2/arb(2)**60
        n += 1; bad += not w.overlaps(o); far = max(far, abs(float((w - o).mid())))
print('Rust enclosures of W compared: %d, disjoint: %d, largest distance of midpoints %.1e' % (n, bad, far))
