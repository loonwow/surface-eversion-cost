exec(open("rel.py").read())
import math
# A,B (complete periods) recomputed
getcontext().prec=330
def nodes2(n):
    ns={}; exec(open("fam.py").read().split("def mul")[0].replace("PREC=int(sys.argv[1]); N=int(sys.argv[2])","PREC=330; N=0"),ns); return ns["nodes"](n)
def sincos(x):
    s=Dc(0); c=Dc(1); term=Dc(1); n=1
    while abs(term)>Dc(10)**-325:
        term*=x/n
        if n%4==1: s+=term
        elif n%4==2: c-=term
        elif n%4==3: s-=term
        else: c+=term
        n+=1
    return s,c
f=lambda t:4-3*t*(1-t)**2; t=Dc("1.849148224524920985")
for i in range(40): t-=f(t)/(-3*(1-t)**2+6*t*(1-t))
s0=t.sqrt(); A=B=Dc(0)
for x,w in nodes2(520):
    sn,cs=sincos(x*PI/2); s=s0*sn; g=s0*cs/(4-3*s*s*(1-s*s)**2).sqrt()*w*PI/2; A+=g; B+=g*s**4
for p in (2,3):
    v=[Dc(x) for x in open(f"v{p}.txt").read().split()]; a0,a2,a4=v[:3]; per=v[3:11]; err=v[11]
    r=Dc(2*p-1).sqrt()
    for lab,X in (("a4",a4),("a2",a2),("a0",a0)):
        if p==2:
            base=[("1",Dc(1)),("pi",PI),("A",A),("B",B)]
            dg=140
        else:
            base=[("1",Dc(1)),("pi",PI)]+[(f"I{k}",per[k]) for k in range(7)]
            dg=150
        names=[n for n,_ in base]+["r*"+n for n,_ in base]; vals=[x for _,x in base]+[r*x for _,x in base]
        run(f"p={p} {lab}",X,names,vals,dg)
