from decimal import Decimal as Dc, getcontext
import itertools
exec(open("hp.py").read().split("def compute")[0].replace("int(sys.argv[1])","340"))
V=[Dc(v) for v in open("vals.txt").read().split()]
C,K=V[0],V[1:]
def lll_relation(vals,digits,delta=Fr(3,4)):
    """integer relation via exact-integer LLL (de Weger)"""
    n=len(vals); N=Dc(10)**digits
    B=[[int(i==j) for j in range(n)]+[int((vals[i]*N).to_integral_value())] for i in range(n)]
    m=n; d=[1]+[0]*m; lam=[[0]*m for _ in range(m)]
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    def gso(k):
        for j in range(k+1):
            u=dot(B[k],B[j])
            for i in range(j): u=(d[i+1]*u-lam[k][i]*lam[j][i])//d[i]
            if j<k: lam[k][j]=u
            else: d[k+1]=u
    def red(k,l):
        if 2*abs(lam[k][l])<=d[l+1]: return
        q=(2*lam[k][l]+d[l+1])//(2*d[l+1]); B[k]=[a-q*b for a,b in zip(B[k],B[l])]; lam[k][l]-=q*d[l+1]
        for i in range(l): lam[k][i]-=q*lam[l][i]
    gso(0); k=1; kmax=0
    while k<m:
        if k>kmax: kmax=k; gso(k)
        red(k,k-1)
        if 4*(d[k+1]*d[k-1]+lam[k][k-1]**2)<3*d[k]**2:
            B[k],B[k-1]=B[k-1],B[k]
            for j in range(k-1): lam[k][j],lam[k-1][j]=lam[k-1][j],lam[k][j]
            l=lam[k][k-1]; Bv=(d[k-1]*d[k+1]+l*l)//d[k]
            for i in range(k+1,kmax+1):
                t=lam[i][k]; lam[i][k]=(d[k+1]*lam[i][k-1]-l*t)//d[k]; lam[i][k-1]=(Bv*t+l*lam[i][k])//d[k+1]
            d[k]=Bv; k=max(k-1,1)
        else:
            for l in range(k-2,-1,-1): red(k,l)
            k+=1
    return B[0][:n],B[0][n]
def pi():
    getcontext().prec=350
    def at(x):
        x=Dc(1)/x; s=t=x; k=1
        while abs(t)>Dc(10)**-348: t*=-x**0*0+1 if False else 1; break
        s=x; p=x; k=1
        while True:
            p*=x*x; k+=2; t=p/k*(-1)**((k-1)//2)
            if abs(t)<Dc(10)**-348: return s
            s+=t
    return 16*at(Dc(5))-4*at(Dc(239))
PI=pi(); L2=Dc(2).ln()
names=["C","1","log2","pi","K0","K1","K2","K3","K4","K5"]+["T1","T2","T0"]; base=[C,Dc(1),L2,PI]+K
def go(idx,sq,digits):
    vals=[base[i] for i in idx]; labs=[names[i] for i in idx]
    if sq: vals+= [base[i]*s3 for i in idx[1:]]; labs+=["r3*"+names[i] for i in idx[1:]]
    co,res=lll_relation(vals,digits)
    size=max(len(str(abs(c))) for c in co)
    print(digits,"basis",len(vals),"max digits in coeffs",size,"residual",res,flush=True)
    return labs,vals,co,size
for idx,sq in (([0,1,4,5,7,8,10,12],True),([0,1,2,4,5,7,8,10,11,12],True),([0,1,2,3,4,5,7,8,10,11,12],True)):
    labs,vals,co,size=go(idx,sq,270)
    r=sum(c*v for c,v in zip(co,vals))
    print(" relation:",{l:c for l,c in zip(labs,co) if c}, "value at 125 digits: %.3E"%r)
    if abs(r)<Dc(10)**-285 and co[0]!=0: print("FOUND"); break
