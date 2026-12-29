# exact arithmetic in Q(sqrt3)[i][w]: Phi=N/D has Phi'.Phi'=0 (minimal surface), simple poles, and sum N^2=-D D*/4
from fractions import Fraction as Fr
class A:  # a+b r3 + i(c+d r3)
    def __init__(s,*v): s.v=tuple(map(Fr,list(v)+[0]*(4-len(v))))
    def __add__(s,o): return A(*[p+q for p,q in zip(s.v,o.v)])
    def __mul__(s,o):
        a,b,c,d=s.v;e,f,g,h=o.v
        return A(a*e+3*b*f-c*g-3*d*h, a*f+b*e-c*h-d*g, a*g+3*b*h+c*e+3*d*f, a*h+b*g+c*f+d*e)
def mul(p,q):
    r=[A()]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]=r[i+j]+x*y
    return r
def add(p,q):
    n=max(len(p),len(q)); p=p+[A()]*(n-len(p)); q=q+[A()]*(n-len(q)); return [x+y for x,y in zip(p,q)]
sc=lambda k,p:[A(k)*x for x in p]; dif=lambda p:[A(k)*p[k] for k in range(1,len(p))]
z,o,i=A(),A(1),A(0,0,1); N=[[z,A(0,0,-1),z,i],[z,o,z,o],[A(0,0,Fr(1,2)),z,z,z,A(0,0,Fr(1,2))]]
D=[A(-1),z,A(0,2),z,o]; Ds=[A(-1),z,A(0,-2),z,o]
s=[z];t=sc(Fr(1,4),mul(D,Ds))
for n in N:
    k=add(mul(dif(n),D),sc(-1,mul(n,dif(D)))); s=add(s,mul(k,k)); t=add(t,mul(n,n))
print("sum (N'D-ND')^2 == 0:",all(not any(x.v) for x in s),"; sum N^2 + D D*/4 == 0:",all(not any(x.v) for x in t))
# w^2=-sqrt3+-2: distinct nonzero roots, so D has 4 simple zeros
