#!/usr/bin/env python3
"""Stand-alone audit (29 Dec 2026), after a review by Gemini passed on by the owner. Uses no code of the checkers.
Exact arithmetic (fractions, and numbers a+b*sqrt3) unless a line says "numerics".
Run in the folder certify/:  python3 one-formula/audit/audit_independent.py"""
import re,sys,math,cmath,hashlib
from fractions import Fraction as F
import os; here=sys.argv[1] if len(sys.argv)>1 else os.path.dirname(os.path.abspath(__file__))+'/../..'
bad=0
def ok(n,c):
    global bad
    bad+=not c; print(('ok    ' if c else 'FAIL  ')+n)
rd=lambda f:[tuple(map(int,l.split())) for l in open(here+'/'+f) if l.strip() and not l.startswith('#')]
one=rd('one-formula/coeffs.txt'); old=rd('exact/coeffs.txt')
lean=[tuple(map(int,m)) for m in re.findall(r'^\s*\((\d), (\d), (\d), (\d), (-?\d+), (-?\d+), (-?\d+)\)',open(here+'/exact/lean-full/src/Spec.lean').read(),re.M)]
for f in ('exact/coeffs.txt','one-formula/coeffs.txt'): print('      sha256 %s  %s'%(hashlib.sha256(open(here+'/'+f,'rb').read()).hexdigest(),f))
ok('1a table in exact/coeffs.txt = table in one-formula/coeffs.txt (k=1,2,3), 42 rows',sorted(old)==sorted(r for r in one if r[0]<4) and len(old)==42)
ok('1b the same table in Lean (Spec.coeffs)',sorted(lean)==sorted(old))
ok('1c the final sphere is 6(y,x,-zeta)',sorted(r for r in one if r[0]==4)==sorted([(4,0,1,0,393216,0,0),(4,1,0,0,0,393216,0),(4,0,0,1,0,0,-393216)]))
def printed(f):         # the table as printed in the paper (LaTeX source)
    rows=[];k=0
    for l in open(f):
        m=re.search(r'\\toprule \$C_(\d)\$',l); k=int(m[1]) if m else k
        m=re.match(r'\$(.*?)\$((?: & \$-?\d+\$){3})',l)
        if m and k:
            e={v:0 for v in ('x','y','zeta')}
            for v,_,p in re.findall(r'(x|y|\\zeta)\s*(\^\{?(\d)\}?)?',m[1]): e[v.strip('\\')]+=int(p or 1)
            rows.append((k,e['x'],e['y'],e['zeta'],*map(int,re.findall(r'\$(-?\d+)\$',m[2]))))
        if 'tab:coef' in l and 'label' in l: break
    return rows
ok('1d the table printed in the paper (paper.tex)',sorted(printed(here+'/../paper/paper.tex'))==sorted(old))
def poly(k,c): return {r[1:4]:r[4+c] for r in old if r[0]==k and r[4+c]}
def sub(p,sig):          # substitute variable i -> sign * variable j, sig[i]=(sign,j)
    q={}
    for m,v in p.items():
        e=[0,0,0]
        for i in range(3): s,j=sig[i]; e[j]+=m[i]; v*=s**m[i]
        q[tuple(e)]=q.get(tuple(e),0)+v
    return {m:v for m,v in q.items() if v}
sg=lambda p,s:{m:s*v for m,v in p.items()}
# z -> -z is (x,y,zeta) -> (-x,-y,zeta); sigma: z -> i/conj z is (x,y,zeta) -> (-y,x,-zeta); R(X,Y,Z) = (-Y,X,Z)
for k in (1,2,3):
    P=[poly(k,c) for c in range(3)]
    h=[sub(p,[(-1,0),(-1,1),(1,2)]) for p in P]
    ok('2  half turn: C_%d(-z) = diag(-1,-1,1) C_%d(z)'%(k,k),h==[sg(P[0],-1),sg(P[1],-1),P[2]])
    s=[sub(p,[(-1,1),(1,0),(-1,2)]) for p in P]; e=(-1)**k
    ok('3  quarter turn: C_%d o sigma = (-1)^%d R C_%d'%(k,k,k),s==[sg(P[1],-e),sg(P[0],e),sg(P[2],e)])
class Q3:                # a + b sqrt3
    def __init__(s,a,b=0): s.a,s.b=F(a),F(b)
    def __add__(s,o): return Q3(s.a+o.a,s.b+o.b)
    def __mul__(s,o):
        o=o if isinstance(o,Q3) else Q3(o); return Q3(s.a*o.a+3*s.b*o.b,s.a*o.b+s.b*o.a)
    def __eq__(s,o): return s.a==o.a and s.b==o.b
    def __float__(s): return float(s.a)+float(s.b)*3**.5
def speed(axis,zs):      # C1(p).n, n = (+-sqrt(2/3) on this axis, 1/sqrt3 on the third), p = the same with zs/sqrt3 on the third
    t=Q3(0)
    for comp in (axis,2):
        for m,v in poly(1,comp).items():
            if m[1-axis]: continue
            d=m[axis]+(comp==axis); assert d%2==0     # even power: sqrt2 and the sign +- both drop out, so both sheets agree
            w=Q3(F(2,3)**(d//2))
            for _ in range(m[2]+(comp==2)): w=w*Q3(0,F(1,3))
            t=t+w*F(v*zs**m[2],65536)
    return t
a,c=speed(0,1),speed(1,-1); want=Q3(F(1129471,9*65536),F(85784,3*65536)); v=1.5*float(a)
ok('4a speed C1.n at two of the four sheets is exactly (1129471/9+85784/sqrt3)/65536 = %.6f'%float(a),a==want)
ok('4b and exactly the opposite at the other two; times 3/2: v = %.6f, not 0'%v,c==Q3(-want.a,-want.b) and v>1)
r3=3**.5; D=lambda z:z**4+2*r3*z*z-1
N=lambda z:(1j*(z**3-z),z**3+z,.5j*(z**4+1))
n=[]; zz=[s*cmath.sqrt(q) for q in (2-r3,-2-r3) for s in (1,-1)]
def cross(u,v): return [u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]]
dot=lambda a,b:sum(p*q for p,q in zip(a,b))
for z in zz:
    x=cross([w.real for w in N(z)],[w.imag for w in N(z)]); l=math.copysign(math.sqrt(dot(x,x)),x[2]); n.append([t/l for t in x])
q=(2/3)**.5; w=[[q,0,1/r3],[-q,0,1/r3],[0,q,1/r3],[0,-q,1/r3]]
ok('5a numerics: D is 0 at z^2 = 2-sqrt3 (upper half of the sphere, height 1/sqrt3) and z^2 = -2-sqrt3 (height -1/sqrt3)',max(abs(D(z)) for z in zz)<1e-9 and all(abs((1-abs(z)**2)/(1+abs(z)**2)-s/r3)<1e-9 for z,s in zip(zz,(1,1,-1,-1))))
ok('5b numerics: the four tangent planes there have the normals named in the paper',all(min(max(abs(x-y) for x,y in zip(a_,b)) for b in w)<1e-9 for a_ in n))
det=lambda m: m[0][0] if len(m)==1 else sum((-1)**j*m[0][j]*det([r[:j]+r[j+1:] for r in m[1:]]) for j in range(len(m)))
d4=det([w[i]+[-v if i<2 else v] for i in range(4)])
ok('5c numerics: determinant of the four normals in space-time = %.4f, not 0'%d4,abs(d4)>1)
def surf(z,s):           # F_s from the formulas in the paper
    X=N(z); d=D(z); ds=z**4-2*r3*z*z-1; dc=d.conjugate()
    A=[(t*dc).real for t in X]; A[2]+=.5*abs(d)**2
    C=.5*sum(abs(t)**2 for t in X)-.125*(ds*dc).real+(X[2]*dc).real+.25*abs(d)**2
    m=1+abs(z)**2; p=(2*z.real/m,2*z.imag/m,(1-abs(z)**2)/m); u=1.5*s; f=[t/C for t in A]
    for r in old:
        t=u**r[0]*p[0]**r[1]*p[1]**r[2]*p[2]**r[3]/65536
        for i in range(3): f[i]+=t*r[4+i]
    e=(p[1],p[0],-p[2]); return [(1-s*s)*f[i]+6*s**5*e[i] for i in range(3)]
def dens(x,y,s,h=1e-3):  # two step sizes, extrapolated
    return (4*dens1(x,y,s,h)-dens1(x,y,s,2*h))/3
def dens1(x,y,s,h):  # ((k1+k2)/2)^2 dA straight from the definition: k1, k2 are the eigenvalues of the shape operator; derivatives by differences
    g={(i,j):surf(complex(x+i*h,y+j*h),s) for i in (-1,0,1) for j in (-1,0,1)}; T=range(3)
    fx=[(g[1,0][i]-g[-1,0][i])/2/h for i in T]; fy=[(g[0,1][i]-g[0,-1][i])/2/h for i in T]
    xx=[(g[1,0][i]+g[-1,0][i]-2*g[0,0][i])/h/h for i in T]; yy=[(g[0,1][i]+g[0,-1][i]-2*g[0,0][i])/h/h for i in T]
    xy=[(g[1,1][i]+g[-1,-1][i]-g[1,-1][i]-g[-1,1][i])/4/h/h for i in T]
    nn=cross(fx,fy); W=math.sqrt(dot(nn,nn)); E,B,G=dot(fx,fx),dot(fx,fy),dot(fy,fy); e,f,k=(dot(t,nn)/W for t in (xx,xy,yy))
    dd=E*G-B*B; S=[[(G*e-B*f)/dd,(G*f-B*k)/dd],[(E*f-B*e)/dd,(E*k-B*f)/dd]]
    tr=S[0][0]+S[1][1]; de=S[0][0]*S[1][1]-S[0][1]*S[1][0]; r=math.sqrt(max(tr*tr-4*de,0)); k1,k2=(tr+r)/2,(tr-r)/2
    return ((k1+k2)/2)**2*W
def gl(n):               # Gauss-Legendre nodes
    out=[]
    for i in range(n):
        x=math.cos(math.pi*(i+.75)/(n+.5))
        for _ in range(100):
            p0,p1=1.,x
            for k in range(2,n+1): p0,p1=p1,((2*k-1)*x*p1-(k-1)*p0)/k
            dp=n*(x*p1-p0)/(x*x-1); dx=p1/dp; x-=dx
            if abs(dx)<1e-15: break
        out.append((x,2/((1-x*x)*dp*dp)))
    return out
def energy(s,nr=36,nt=96):   # disc |z|<=1 at time s, plus the disc at time -s, which is the outside |z|>=1 at time s (F_-s o sigma = R F_s)
    t=0
    for u in (s,-s):
        for x,wt in gl(nr):
            r=(x+1)/2
            for j in range(nt): a_=2*math.pi*j/nt; t+=wt/2*r*2*math.pi/nt*dens(r*math.cos(a_),r*math.sin(a_),u)
    return t/math.pi
print('      from here on numerics: ((k1+k2)/2)^2 dA is computed from the definition of the principal curvatures and summed over the sphere')
w0=energy(0)
for s,e,x in ((0,16,w0),(.5,11.2012,energy(.5)),(1,4,energy(1))): ok('6  W(F_%s) = %.6f pi, expected %s pi'%(s,x,e),abs(x-e)<2e-4)
hh=.0025; q1,q2=(2*(energy(h)-w0)/h**2 for h in (hh,2*hh)); w2=(4*q1-q2)/3   # step to 0; with a single step of 0.02 one gets -7.01, which is wrong
import random; random.seed(1); e7=0
for _ in range(300):
    z=complex(random.gauss(0,1),random.gauss(0,1)); s=random.uniform(-1,1); a_=surf(z,s); b_=surf(1j/z.conjugate(),-s); e7=max(e7,abs(b_[0]+a_[1]),abs(b_[1]-a_[0]),abs(b_[2]-a_[2]))
ok("7  F_-s(i/conj z) = R F_s(z) at 300 random points (error %.0e; exact proof: Lean, flip_mirror). So W(F_-s) = W(F_s) and the slope at s = 0 is 0"%e7,e7<1e-9)
ok("8  W''(0) = %.2f pi, below 0 (Lean's bounds for W'' on 0 <= s <= 0.0133: between -11.24 pi and -2.60 pi)"%w2,-11.24<w2<-2.6)
# no crease on a grid: |f_x x f_y| (1+|z|^2)^2/4 is the stretching of area, compared with a unit sphere; scale-free: divided by the largest value at that time
low=(9,)
for i in range(21):
    s=i/20; v=[]
    for u in ((s,-s) if s else (0,)):
        for r in [k/24 for k in range(25)]:
            for j in range(48 if r else 1):
                z=r*cmath.exp(2j*math.pi*j/48); h=1e-4
                fx=[(a_-b_)/2/h for a_,b_ in zip(surf(z+h,u),surf(z-h,u))]; fy=[(a_-b_)/2/h for a_,b_ in zip(surf(z+1j*h,u),surf(z-1j*h,u))]
                n_=cross(fx,fy); v.append(math.sqrt(dot(n_,n_))*(1+abs(z)**2)**2/4)
    low=min(low,(min(v)/max(v),min(v),s))
ok('9  no crease at about 47000 sample points, 21 times: smallest area stretching %.4f (unit sphere = 1), at s = %.2f. A sample cannot exclude a crease in between; the two programs do'%(low[1],low[2]),low[1]>1e-3)
print('all checks passed' if not bad else '%d FAILED'%bad); sys.exit(bad>0)
