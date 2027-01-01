"""Tries to break balls.py: random complex points of random polydiscs must obey the claimed bound M, and a crease must be refused."""
import random, math, cmath
from check import *
r3=math.sqrt(3); kc=lambda a,b=1: r3 if a=='r3' else a/b
random.seed(11); n=bad=0; tight=0
def f(x,y,c,s):
    S=pieces(x,y,kc,1+0j); m,g=mg(combine(S,1,s) if c==1 else combine(S,s,1)); return m*m/(4*g*g*cmath.sqrt(g)),g
for _ in range(25):
    r=math.sqrt(random.random()); th=random.random()*math.pi; x0,y0=r*math.cos(th),r*math.sin(th); R=random.choice((.004,.01,.02))
    try: MG=patch_mg(arb(x0),arb(y0),arb(R),k)
    except Fail: continue
    for J in random.sample(JOBS,20):
        c,j,sg=J; s0=float(sg*center(c,j)) if c else 0.; Rs=float(KS*half(c,j)) if c else float(RZ[j])
        try: M=float(density_bound(MG[chart(J)],arb(s0),arb(Rs)))
        except Fail: continue
        for _ in range(20):
            e=[cmath.exp(2j*math.pi*random.random()) for _ in range(3)]
            v,g=f(x0+R*e[0],y0+R*e[1],chart(J),s0+Rs*e[2]); n+=1; bad+= abs(v)>M*(1+1e-9); tight=max(tight,abs(v)/M)
print("points",n," above the bound:",bad," largest |f|/M: %.3f"%tight)
# a surface with a crease: P = (x^2, y, x^3)-like, g = 0 at x=0. Must be refused on a patch that contains x = 0.
X=Jet([W({(1,0):arb(.01)}),W({(0,0):arb(1)})]+[W({(0,0):arb(0)})]*4); Y=Jet([W({(0,1):arb(.01)}),W({(0,0):arb(0)}),W({(0,0):arb(1)})]+[W({(0,0):arb(0)})]*3)
P=[X*X,Y,X*X*X]; o=lambda w: W({e:arb_poly([v]) for e,v in w.c.items()},w.t)
try: density_bound(mg([[o(P[i].c[q]) for i in range(3)] for q in range(6)]),arb(.1),arb(.01)); print("crease NOT refused")
except Fail: print("crease refused")
