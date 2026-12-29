import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
"""Extra tests written by the reviewer. usage: test_extra.py DIR   (DIR holds cert and assemble.py)"""
import sys,os,subprocess,math,tempfile
DIR=sys.argv[1]; sys.path.insert(0,DIR); sys.dont_write_bytecode=True
import assemble as A
from fractions import Fraction as Fr
A.TEST=True; D=1<<26; bad=[]
def ck(name,ok,info=''): print(('ok   ' if ok else 'FAIL '),name,info); ok or bad.append(name)
def cert(co,jobs,psi,dd,dn):
    t=tempfile.mkdtemp(); open(t+'/c','w').write('\n'.join(co)+'\n'); open(t+'/j','w').write('\n'.join(jobs)+'\n')
    p=subprocess.run([DIR+'/cert',t+'/c',t+'/j',t+'/o',str(psi),str(dd),str(dn),'1'],stderr=subprocess.DEVNULL)
    return A.parse(t+'/o') if p.returncode==0 else {}
ident=lambda k,m=65536:[f'{k} 1 0 0 {m} 0 0',f'{k} 0 1 0 0 {m} 0',f'{k} 0 0 1 0 0 {m}']
# E1 coarse nodes: low degree, no tolerance -> the error terms are large and must still cover the truth
nj=lambda i,ss,tol:' '.join(map(str,[i,0,0,len(ss)]+ss+[tol,0]))
sph=ident(1); ell=ident(0)+['1 0 0 1 0 0 65536']
def ellW(s): # exact-ish energy of semi-axes 1,1,1+s
    n=20000;c=1+s;t=0
    for i in range(n):
        th=(i+.5)*math.pi/n;q=math.sqrt(math.cos(th)**2+c*c*math.sin(th)**2);t+=((c/q**3+c/q)/2)**2*2*math.pi*math.sin(th)*q
    return t*math.pi/n
eref=ellW(1.)
for dn in range(2,8):
    r=cert(sph,[nj(1,[D],10**18)],0,6,dn)
    if 1 in r and 'bad' not in r[1]: s,a,b=r[1]['nodes'][0]; ck(f'E1 sphere deg {dn}',a<=4*A.PLO and b>=4*A.PHI,'%.4f %.4f'%(a,b))
    else: ck(f'E1 sphere deg {dn}',False,'no result')
    r=cert(ell,[nj(1,[D],10**18)],0,6,dn)
    if 1 in r and 'bad' not in r[1]: s,a,b=r[1]['nodes'][0]; ck(f'E1 ellipsoid deg {dn}',a<=eref+1e-6 and b>=eref-1e-6,'%.4f %.4f %.4f'%(a,eref,b))
    else: ck(f'E1 ellipsoid deg {dn}',False,'no result')
# E2 disc bound on P=(1+s+s^2+s^3)*sphere: with L=lam(c+r)/lam(c) the exact value of the bound formula is 4 pi L^10 (2-L^4)^(-5/2)
lam=lambda s:1+s+s*s+s**3
sc=ident(0)+ident(1)+ident(2)+ident(3)
for c,r in((0,.002),(0,.1),(.5,.05),(.75,.03)):
    J=cert(sc,[f'1 {int(c*D)} {int(r*D)} 0 0 {2*10**10}'],0,6,12); L=lam(c+int(r*D)/D)/lam(c); ex=4*math.pi*L**10*(2-L**4)**-2.5
    ok=1 in J and 'bad' not in J[1]; B=float(J[1]['B']) if ok else -1
    ck(f'E2 disc c={c} r={r}',ok and ex*(1-1e-9)<=B<=1.25*ex,'B %.4f formula %.4f'%(B,ex))
J=cert(sc,[f'1 0 {int(.2*D)} 0 0 {2**39*100}'],0,6,8); ck('E2 disc with G>1 refused',1 in J and 'bad' in J[1])
# E2b a disc whose edge contains a real crease must be refused although its centre is fine
cr=ident(0)+['1 0 0 1 0 0 -131072']
J=cert(cr,[f'1 {D//4} {int(.26*D)} 0 0 {2**39*1000}'],0,6,8); ck('E2b crease off centre refused',1 in J and 'bad' in J[1])
# E3 slope bound against the worst admissible W: coefficients +-B/r^k, node errors +-e, signs chosen against the bound at a point
def dl(xi,i,x): # l_i(x), l_i'(x) straight from the products
    n=len(xi);d=[xi[i]-xi[j] for j in range(n) if j!=i];o=[xi[j] for j in range(n) if j!=i];v=Fr(1)
    for a,b in zip(d,o): v*=(x-b)/a
    g=Fr(0)
    for m in range(n-1):
        t=1/d[m]
        for a in range(n-1):
            if a!=m: t*=(x-o[a])/d[a]
        g+=t
    return v,g
def adversary(c,h,r,B,xi,zero,e,x,KM):
    n=len(xi);l=[dl(xi,i,x) for i in range(n)]; LL=[2*v+x*g if zero else g for v,g in l]; q=h/r
    sg=[1 if v>=0 else -1 for v in LL]; k0=2 if zero else 0; nodes=[];co={}
    for k in range(k0,KM):
        j=k-k0; ex=((2+j)*x**j if zero else (j*x**(j-1) if j else Fr(0))); er=ex-sum(xx**j*u for xx,u in zip(xi,LL))
        co[k]=1 if er>=0 else -1
    for i,xx in enumerate(xi):
        s=c+h*xx; w=sum(t*B*(q*xx)**k for k,t in co.items()); # true W (minus 16 pi when zero)
        ee=e*s*s if zero else e
        mid=w-sg[i]*ee   # the reported interval contains w at its unfavourable end
        off=(16*A.PLO,16*A.PHI) if zero else (0,0)
        nodes.append((s,mid-ee+off[0],mid+ee+off[1]))
    s=c+h*x; true=sum(t*B*k*(h*x)**(k-2 if zero else k-1)/r**k for k,t in co.items() if k)
    return nodes,true
xi=[Fr(round(1024*math.cos(math.pi*(2*i+1)/12)),1024) for i in range(6)]
import random; random.seed(5); wd=0
for zero in(False,True):
    for q,KM in((Fr(2,5),70),(Fr(9,10),220)):
        for e in(Fr(0),Fr(1,1000)):
            for x in(Fr(1),Fr(1,2),Fr(-7,8),Fr(1,64),Fr(random.randint(1,999),1000)):
                if zero and x<=0: continue
                c=Fr(0) if zero else Fr(1,2);h=Fr(1,20);r=h/q;B=Fr(3)
                nodes,true=adversary(c,h,r,B,xi,zero,e,x,KM); b=A.check(c,h,r,B,nodes,zero)
                ok=b>=true*(1-Fr(1,10**9)); wd+=not ok
                if not ok: print('   zero',zero,'q',q,'e',e,'x',x,'true %.4g bound %.4g'%(true,b))
ck('E3 slope bound against adversarial W',wd==0,f'{wd} violations')
# E3b polynomial of degree < n, no slack: only the subinterval remainder protects the bound between midpoints
f=lambda s:(s-Fr(1,2))**4*1000; nodes=[(Fr(1,2)+x/20,f(Fr(1,2)+x/20),f(Fr(1,2)+x/20)) for x in xi]
b=A.check(Fr(1,2),Fr(1,20),Fr(10**6),Fr(1),nodes,False); ck('E3b subinterval remainder',b>=4000*Fr(1,20)**3,'%.5f >= 0.5'%b)
# E4 plan/coverage and energy
print('FAILED: '+', '.join(bad) if bad else 'ALL EXTRA TESTS PASSED'); sys.exit(bool(bad))
