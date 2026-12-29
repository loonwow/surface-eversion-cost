from decimal import Decimal as Dc, getcontext
exec(open(__import__("os").path.join("..","ps.py")).read().split("names=")[0].replace('exec(open("hp.py").read().split("def compute")[0].replace("int(sys.argv[1])","340"))\nV=[Dc(v) for v in open("vals.txt").read().split()]\nC,K=V[0],V[1:]\n','from fractions import Fraction as Fr\n'))
getcontext().prec=340
PI=pi(); getcontext().prec=320
AB=[Dc(v) for v in open("/tmp/cf/vals.txt").read().split()]
# complete periods A, B for p=2
exec(open("../per.py").read().split("def sincos")[0].split("PI=pi_(); getcontext().prec=340")[0] if False else "")
def run(label,target,names,vals,digits):
    co,res=lll_relation([target]+vals,digits)
    r=sum(c*v for c,v in zip(co,[target]+vals))
    ok=abs(r)<Dc(10)**-(digits+6) and co[0]!=0
    print(label,"FOUND" if ok else "no relation", {n:c for n,c in zip(["X"]+names,co) if c} if ok else "(smallest candidate has %d-digit numbers)"%max(len(str(abs(c))) for c in co),"check %.1E"%r,flush=True)
    return ok
