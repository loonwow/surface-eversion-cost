exec(open("ps.py").read().split("names=")[0])
getcontext().prec=340
def pi_(): return pi()
PI=pi(); getcontext().prec=340
# root t0>1 of 4-3t(1-t)^2
f=lambda t:4-3*t*(1-t)**2; t=Dc("2.3")
for i in range(60): t-=f(t)/(-3*(1-t)**2+6*t*(1-t))
s0=t.sqrt(); print("t0",str(t)[:30])
def sincos(x):
    s=Dc(0); c=Dc(1); term=Dc(1); n=1
    while abs(term)>Dc(10)**-345:
        term*=x/n
        if n%4==1: s+=term
        elif n%4==2: c-=term
        elif n%4==3: s-=term
        else: c+=term
        n+=1
    return s,c
def full(n):
    nd=nodes(n); A=[Dc(0)]*5
    for x,w in nd:
        ph=x*PI/2; sn,cs=sincos(ph); s=s0*sn
        g=s0*cs/(4-3*s*s*(1-s*s)**2).sqrt()*w*PI/2
        for k in (0,2,4): A[k]+=g*s**k
    return A
A=full(520); B2=full(600); print("diff",[ '%.1E'%(x-y) for x,y in zip(A,B2)]); A=B2
getcontext().prec=340
K0,K4=V[1],V[5]
for lab,vals in (("K0 vs A0",[K0,A[0]]),("K4",[K4,Dc(1),A[0],A[4]]),("K4 with A2",[K4,Dc(1),A[0],A[2],A[4]]),("C",[C,Dc(1),A[0],A[4]]),("C2",[C,Dc(1),A[0],A[2]])):
    co,res=lll_relation(vals,250)
    r=sum(c*v for c,v in zip(co,vals)); print(lab,co,"check %.2E"%r)
print("A0",str(A[0])[:40],"A2",str(A[2])[:40],"A4",str(A[4])[:40])
print("---")
P3=PI*s3
for lab,vals in (("A4",[A[4],Dc(1),PI,P3,A[0],A[2],A[0]*s3,A[2]*s3]),("C",[C,Dc(1),PI,P3,A[0],A[2],s3,A[0]*s3,A[2]*s3])):
    co,res=lll_relation(vals,250); r=sum(c*v for c,v in zip(co,vals)); print(lab,co,"check %.2E"%r)
F_=Dc(363)/10+Dc(1172)/45*A[0]+Dc(1348)/15*A[4]-Dc(674)*s3*PI/135
print("FINAL diff %.2E"%(F_-C)); print(str(F_)[:62])
