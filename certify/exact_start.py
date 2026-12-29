"""Exact algebra for the halfway shape used by certify.py: PROVES by more exact points than the degree (Q(sqrt3,i), no rounding)
 (a) A.A = C * D * Dbar, so A/C = X/|X|^2 with X = A/(D Dbar), the soap film moved off the origin;
 (b) half-turn symmetry built into the quadrature; (c) the 4-fold symmetry Psi(sigma z) = R Psi(z), sigma(z) = i/zbar, R = quarter turn."""
import sys, os, types
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE,os.path.join(HERE,"..","taylor")]
sys.modules.setdefault("numpy",types.ModuleType("numpy")) if False else None
from shape import ExF, Ex, dot
F=ExF(); s,i=F.s,F.i; h=F(1,2)
def poly(co,a,b):                        # homogeneous degree 4
    r=F(0)
    for k,c in enumerate(co):
        t=c
        for _ in range(k): t=t*a
        for _ in range(4-k): t=t*b
        r=r+t
    return r
o,l=F(0),F(1); D=[-l,o,F(2)*s,o,l]; P=[[o,-i,o,i],[o,l,o,l],[i*h,o,o,o,i*h]]; E=[l,o,F(2)*s,o,-l]
cj=lambda p:[Ex(c.v[0],c.v[1],-c.v[2],-c.v[3]) for c in p]
def AC(al,be,alb,beb):
    Dv,Db=poly(D,al,be),poly(cj(D),alb,beb); p=[poly(q,al,be) for q in P]; pb=[poly(cj(q),alb,beb) for q in P]; p[2]=p[2]+Dv*h; pb[2]=pb[2]+Db*h
    A=[(x*Db+y*Dv)*h for x,y in zip(p,pb)]
    Q=poly(E,al,be)*F(1,4)+poly(P[2],al,be)+Dv*F(1,4); Qb=poly(cj(E),alb,beb)*F(1,4)+poly(cj(P[2]),alb,beb)+Db*F(1,4)
    return A,(Q*Db+Qb*Dv+dot(p,pb)*F(2))*F(1,4),Dv,Db
if __name__=="__main__":
    ok=[True]*3; n=10
    for a in range(-4,n-4):
        for b in range(-4,n-4):          # z = a, zbar = b independent; every identity has degree <= 8 in each, 10 points each way
            z,w=F(a),F(b); A,C,Dv,Db=AC(z,l,w,l)
            ok[0]&=(dot(A,A)-C*Dv*Db).zero()
            B,C2,_,_=AC(-z,l,-w,l); ok[1]&=all(t.zero() for t in (A[0]+B[0],A[1]+B[1],A[2]-B[2],C-C2))
            G,C3,_,_=AC(i,w,-i,z)        # sigma z = i/zbar, conj(sigma z) = -i/z, homogeneous form
            # Psi(sigma z)=G/C3 , want (-A1, A0, A2)/C
            ok[2]&=all((x*C-y*C3).zero() for x,y in zip(G,(-A[1],A[0],A[2])))
    print("PROVED" if all(ok) else "FAIL", ok)
    if not all(ok): sys.exit(1)
