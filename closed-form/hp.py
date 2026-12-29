import sys, time
from decimal import Decimal as Dc, getcontext
from math import comb
from fractions import Fraction as Fr
getcontext().prec=int(sys.argv[1]); PREC=getcontext().prec
s3=Dc(3).sqrt()
from shape import ExF, Ex
F=ExF(); s,i=F.s,F.i
def padd(*ps):
    r={}
    for p in ps:
        for k,v in p.items(): r[k]=r.get(k,F(0))+v
    return {k:v for k,v in r.items() if not v.zero()}
def pmul(a,b):
    r={}
    for (x,y),u in a.items():
        for (p,q),v in b.items(): r[x+p,y+q]=r.get((x+p,y+q),F(0))+u*v
    return {k:v for k,v in r.items() if not v.zero()}
cj=lambda c:Ex(c.v[0],c.v[1],-c.v[2],-c.v[3])
hol=lambda co:{(k,0):c for k,c in enumerate(co) if not c.zero()}
bar=lambda p:{(b,a):cj(v) for (a,b),v in p.items()}
o,l,h=F(0),F(1),F(1,2)
D=hol([-l,o,F(2)*s,o,l]); P=[hol([o,-i,o,i]),hol([o,l,o,l]),hol([i*h,o,o,o,i*h])]
P[2]=padd(P[2],pmul({(0,0):h},D))
S=pmul({(0,0):F(1,4)},padd(*[pmul(padd(p,bar(p)),padd(x,{})) for p,x in []]) if False else {})
# S = |D|^2 |X+c|^2 = 1/4 sum (P Dbar + Pbar D)^2 / |D|^2 ; use exact_start's polynomial and check the identity
import exact_start as es
E_=[l,o,F(2)*s,o,-l]
Qp=padd(pmul({(0,0):F(1,4)},hol(E_)),hol([i*h,o,o,o,i*h]),pmul({(0,0):F(1,4)},D))
PP=[hol([o,-i,o,i]),hol([o,l,o,l]),hol([i*h,o,o,o,i*h])]; PP[2]=padd(PP[2],pmul({(0,0):h},D))
S=pmul({(0,0):F(1,4)},padd(pmul(Qp,bar(D)),pmul(bar(Qp),D),*[pmul({(0,0):F(2)},pmul(p,bar(p))) for p in PP]))
Db=bar(D); DD=pmul(D,Db)
lhs=pmul({(0,0):F(4)},pmul(S,DD))
sq=[padd(pmul(p,Db),pmul(bar(p),D)) for p in PP]
assert not padd(lhs,pmul({(0,0):F(-1)},padd(*[pmul(a,a) for a in sq]))), "S identity"
N1=pmul({(0,0):F(288)},pmul(pmul(S,S),pmul(DD,DD))); N2=pmul({(0,0):F(96)},S)
T=[[1],[0,1]]
for n in range(2,13):
    a=[0]+[2*c for c in T[-1]]; b=T[-2]+[0]*(len(a)-len(T[-2])); T.append([u-v for u,v in zip(a,b)])
dec=lambda q:Dc(q.numerator)/Dc(q.denominator)
def table(N):
    """N(z,w) -> {(rho power, x power): coefficient a+b sqrt3}"""
    out={}
    for (a,b),v in N.items():
        assert (a-b)%2==0 and (N[(b,a)]-cj(v)).zero()
        m=abs(a-b)//2
        for j,c in enumerate(T[m]):
            if c:
                k=((a+b)//2,j); u=out.get(k,(Fr(0),Fr(0))); out[k]=(u[0]+c*v.v[0],u[1]+c*v.v[1])
    return [(k,dec(u)+dec(w)*s3) for k,(u,w) in out.items() if u or w]
T1,T2=table(N1),table(N2)
def nodes(n):
    import math
    out=[]
    for k in range((n+1)//2):
        x=Dc(math.cos(math.pi*(k+.75)/(n+.5)))
        for it in range(40):
            p0,p1=Dc(1),x
            for j in range(2,n+1): p0,p1=p1,((2*j-1)*x*p1-(j-1)*p0)/j
            dp=n*(x*p1-p0)/(x*x-1); dx=p1/dp; x-=dx
            if abs(dx)<Dc(10)**(-PREC//2-5): break
        for j in [0]:
            p0,p1=Dc(1),x
            for j in range(2,n+1): p0,p1=p1,((2*j-1)*x*p1-(j-1)*p0)/j
            dp=n*(x*p1-p0)/(x*x-1)
        w=2/((1-x*x)*dp*dp)
        out.append(((x+1)/2,w/2))
        if not (n%2 and k==n//2): out.append(((1-x)/2,w/2))
    return out
def avg(Tb,power,rho):
    al=(1+rho)**3; be=2*s3*rho*(1-rho); Pq=al*al-be*be; y=al/Pq.sqrt(); root=Pq.sqrt()
    pw=[Dc(1)]
    for k in range(20): pw.append(pw[-1]*rho)
    cx={}
    for (a,j),c in Tb: cx[j]=cx.get(j,Dc(0))+c*pw[a]
    dm=max(cx)
    cm=[Dc(0)]*(dm+1); ib=Dc(1)/be
    for j,c in cx.items():          # x^j = ((M-al)/be)^j
        for k in range(j+1): cm[k]+=c*ib**j*comb(j,k)*(-al)**(j-k)
    Leg=[Dc(1),y]
    for n in range(2,power+1): Leg.append(((2*n-1)*y*Leg[-1]-(n-1)*Leg[-2])/n)
    tot=Dc(0)
    for k,c in enumerate(cm):
        e=k-power
        if e<0: tot+=c*Leg[-e-1]/root**(-e)
        else: tot+=c*sum(comb(e,j)*be**j*al**(e-j)*comb(j,j//2)/Dc(2)**j for j in range(0,e+1,2))
    return tot
def compute(n):
    nd=nodes(n)
    C=sum(w*(avg(T1,6,r)+avg(T2,2,r)) for r,w in nd)
    Q=lambda s:2/(4-3*s*s*(1-s*s)**2).sqrt()-1
    K=[sum(w*s**k/(4-3*s*s*(1-s*s)**2).sqrt() for s,w in nd) for k in range(6)]+[sum(w*Q(s)/(1-s*s) for s,w in nd),sum(w*Q(s)*s/(1-s*s) for s,w in nd),sum(w*Q(s)/s for s,w in nd)]
    return C,K
