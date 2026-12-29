exec(open("fam.py").read().replace('PREC=int(sys.argv[1]); N=int(sys.argv[2]); getcontext().prec=PREC','getcontext().prec=380; PREC=380').split('if __name__')[0])
exec(open("rel.py").read())
import time
getcontext().prec=380
p=3; t0=time.time(); nd=nodes(1700)
a0,a2,a4,_=compute(p,nd); print("computed",time.time()-t0,flush=True)
Q=lambda r:((r**4-r**3+6*r*r-r+1)**2-20*r**3*(1-r)**2)
def periods3(nd):
    out=[Dc(0)]*10
    for rho,w in nd:
        g=1/Q(rho).sqrt()
        for k in range(7): out[k]+=w*g*rho**k
        out[7]+=w*g/(1+rho); out[8]+=w*(g-1)/rho; out[9]+=w*(g-Dc(1)/6)/(1-rho)
    return out
per=periods3(nd); b=periods3(nodes(1500)); err=max(abs(x-y) for x,y in zip(per,b))
c2=compute(3,nodes(1500)); print("errors %.1E %.1E"%(err,abs(c2[2]-a4)),time.time()-t0,flush=True)
open("v3b.txt","w").write("\n".join(map(str,[a0,a2,a4]+per)))
