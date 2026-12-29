import sys, math
from decimal import Decimal as Dc, getcontext
from math import comb
PREC=int(sys.argv[1]); N=int(sys.argv[2]); getcontext().prec=PREC
def nodes(n):
    out=[]
    for k in range((n+1)//2):
        x=Dc(math.cos(math.pi*(k+.75)/(n+.5)))
        for it in range(40):
            p0,p1=Dc(1),x
            for j in range(2,n+1): p0,p1=p1,((2*j-1)*x*p1-(j-1)*p0)/j
            dp=n*(x*p1-p0)/(x*x-1); dx=p1/dp; x-=dx
            if abs(dx)<Dc(10)**(-PREC//2-5): break
        w=2/((1-x*x)*dp*dp)
        out.append(((x+1)/2,w/2))
        if not (n%2 and k==n//2): out.append(((1-x)/2,w/2))
    return out
def mul(a,b):
    r=[Dc(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): r[i+j]+=u*v
    return r
def add(*ps):
    r=[Dc(0)]*max(map(len,ps))
    for p in ps:
        for i,u in enumerate(p): r[i]+=u
    return r
def sc(c,a): return [c*u for u in a]
def div(a,b):
    a=a[:]; q=[Dc(0)]*(len(a)-len(b)+1)
    for i in range(len(q)-1,-1,-1):
        q[i]=a[i+len(b)-1]/b[-1]
        for j,v in enumerate(b): a[i+j]-=q[i]*v
    return q,max(abs(v) for v in a[:len(b)-1])
def avg(poly,power,al,be,root,Leg):
    dm=len(poly)-1; cm=[Dc(0)]*(dm+1); ib=1/be; pa=[Dc(1)]
    for k in range(dm+1): pa.append(pa[-1]*(-al))
    for j,c in enumerate(poly):
        c=c*ib**j
        for k in range(j+1): cm[k]+=c*comb(j,k)*pa[j-k]
    tot=Dc(0)
    for k,c in enumerate(cm):
        e=k-power
        if e<0: tot+=c*Leg[-e-1]/root**(-e)
        else: tot+=c*sum(comb(e,j)*be**j*al**(e-j)*comb(j,j//2)/Dc(2)**j for j in range(0,e+1,2))
    return tot
def compute(p,nd):
    s2=2*p-1; s=Dc(s2).sqrt(); r=2*s/(p-1); k2=(Dc(p-1)/p)**2
    a0=a2=a4=Dc(0); worst=Dc(0)
    for rho,w in nd:
        a=(rho**p).sqrt(); a_2=a*a
        D2=[a_2*a_2+r*r*a_2+1+2*a_2, 2*r*a*(a_2-1), -4*a_2]
        U=[r*a_2, a*(a_2-1)]
        om=[Dc(1),Dc(0),Dc(-1)]
        V=[r*a*(a_2-1), -4*a_2]
        Y=sc(k2,mul(om,mul(V,V)))
        T=add(sc(rho**(2*p-1)+rho,D2), sc(2,add(mul(U,U), sc(-a_2*(a_2+1)**2,om))), Y)
        S,rem=div(T,D2); worst=max(worst,rem)
        al=rho**(2*p-1)+s2*(rho**p+rho**(p-1))+1; be=2*s*a*(1-rho**(p-1))
        root=(al*al-be*be).sqrt(); y=al/root
        Leg=[Dc(1),y]
        for n in range(2,6): Leg.append(((2*n-1)*y*Leg[-1]-(n-1)*Leg[-2])/n)
        A0=32*s2*s2*(p-1)**4*rho**(2*p-4); B0=32*s2*(p-1)**2*rho**(p-2)
        D4=mul(D2,D2); D8=mul(D4,D4)
        av=lambda q,m: avg(q,m,al,be,root,Leg)
        a4+=w*A0*av(D8,6)
        a2+=w*(A0*av(mul(D4,add(sc(2,mul(S,D2)),sc(4,Y))),6)+B0*av(D2,2))
        a0+=w*(A0*av(mul(mul(S,S),D4),6)+B0*av(S,2))
    return a0,a2,a4,worst
def periods(p,nd,K):
    s2=2*p-1
    out=[Dc(0)]*K
    for rho,w in nd:
        al=rho**(2*p-1)+s2*(rho**p+rho**(p-1))+1
        P=al*al-4*s2*rho**p*(1-rho**(p-1))**2
        g=w/(P/(1+rho)**2).sqrt() if p==3 else w/P.sqrt()
        for k in range(K): out[k]+=g*rho**k
    return out
if __name__=="__main__":
    nd=nodes(N); nd2=nodes(N+40)
    for p in (2,3):
        a=compute(p,nd); b=compute(p,nd2); per=periods(p,nd2,8)
        err=max(abs(x-y) for x,y in zip(a[:3],b[:3]))
        print(p,"a0",str(b[0])[:25],"a2",str(b[1])[:25],"a4",str(b[2])[:25],"err %.1E rem %.1E"%(err,b[3]),flush=True)
        open(f"v{p}.txt","w").write("\n".join(map(str,list(b[:3])+per))+f"\n{err}")
