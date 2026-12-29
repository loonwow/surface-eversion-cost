exec(open("rel.py").read()); import sys
getcontext().prec=340; PI=pi(); getcontext().prec=380
v=[Dc(x) for x in open("v3b.txt").read().split()]; a0,a2,a4=v[:3]; per=v[3:]; r=Dc(5).sqrt(); L2=Dc(2).ln()
base=[("1",Dc(1)),("pi",PI),("log2",L2)]+[(f"I{k}",per[k]) for k in range(7)]+[("Jm",per[7]),("J0",per[8]),("J1",per[9])]
# first drop any identities among the constants themselves
dg=int(sys.argv[1])
keep=[]
names=[n for n,_ in base]; vals=[x for _,x in base]
for it in range(6):
    co,res=lll_relation(vals,dg); s=sum(c*v for c,v in zip(co,vals))
    if abs(s)<Dc(10)**-(dg+12):
        rel={n:c for n,c in zip(names,co) if c}; print("identity",rel,flush=True)
        drop=max((i for i,c in enumerate(co) if c),key=lambda i:i); names.pop(drop); vals.pop(drop)
    else: break
print("basis",names,flush=True)
names2=names+["r*pi","r*log2"]; vals2=vals+[r*PI,r*L2]
for lab,X in (("a4",a4),("a2",a2),("a0",a0),("C_c=2/3",a0+a2*Dc(4)/9+a4*Dc(16)/81)): run("p=3 "+lab,X,names2,vals2,dg)
