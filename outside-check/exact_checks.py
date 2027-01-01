"""exact algebra (sympy): the closed form of Psi, and the symmetry that lets one disc do the work of the sphere"""
import sympy as sp
from surface import *
x,y=sp.symbols('x y',real=True); r3=sp.sqrt(3)
k=lambda a,b=1: r3 if a=='r3' else sp.Rational(a,b)
Psi,U1,U2,U3,(DD,A,C)=pieces(x,y,k,sp.Integer(1))
z0=lambda e: sp.expand(sp.numer(sp.together(e)))==0
# Psi = X/|X|^2 with X = A/|D|^2, i.e. |A|^2 = C |D|^2
print("Psi = X/|X|^2:", sp.expand(sum(a.c[0]**2 for a in A)-C.c[0]*DD.c[0])==0)
q=x*x+y*y                                   # sigma(z) = i/conj z = i z/|z|^2
sub={x:-y/q,y:x/q}
f=lambda e: e.subs(sub,simultaneous=True)
for name,V,sg in (("Psi",Psi,1),("U1",U1,-1),("U2",U2,1),("U3",U3,-1)):
    v=[a.c[0] for a in V]; w=[f(e) for e in v]; R=[-v[1],v[0],v[2]]
    print(name,"o sigma =",("+" if sg>0 else "-")+"R",name,":",all(z0(a-sg*b) for a,b in zip(w,R)))
    m=[e.subs({x:-x,y:-y},simultaneous=True) for e in v]
    print("   half turn:",all(z0(a-b) for a,b in zip(m,[-v[0],-v[1],v[2]])))
