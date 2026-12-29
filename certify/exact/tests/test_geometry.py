import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import sys,math,subprocess,os
sys.path[:0]=['.','.']; T='tests/tmp'; os.makedirs(T,exist_ok=True)
import ref_numeric as rn, assemble as A
A.TEST=True
D=1<<26
co=[l.split() for l in open('coeffs.txt')]
def cert(name,coeffs,jobs,psi=1,dd=6,dn=14):
    open(f'{T}/{name}.co','w').write('\n'.join(coeffs)+'\n');open(f'{T}/{name}.jobs','w').write('\n'.join(jobs)+'\n')
    if os.path.exists(f'{T}/{name}.out'): os.remove(f'{T}/{name}.out')
    subprocess.run(['./cert',f'{T}/{name}.co',f'{T}/{name}.jobs',f'{T}/{name}.out',str(psi),str(dd),str(dn),'3'],check=True)
    return A.parse(f'{T}/{name}.out')
orig=[' '.join(l) for l in co]
nodejob=lambda i,ss,tol=3*10**9:' '.join(map(str,[i,0,0,len(ss)]+ss+[tol,0]))
def show(J,i): return 'REFUSED: '+J[i]['raw'].split('REFUSED')[1] if 'bad' in J[i] else [(float(s),float(a)/math.pi,float(b)/math.pi) for s,a,b in J[i]['nodes']]
# 1 round sphere, s=1/2 and 1, and an ellipsoid-like (X,Y,Z)->(X,Y,sZ+Z) with known W(axes 1,1,2)
sph=['1 1 0 0 65536 0 0','1 0 1 0 0 65536 0','1 0 0 1 0 0 65536']
r=cert('sphere',sph,[nodejob(1,[D//2,D]),nodejob(2,[-D])],0)
for i in(1,2):
    for s,a,b in r[i]['nodes']: assert a<=4*A.PLO and b>=4*A.PHI and b-a<1e-5
print('1 sphere: 4 pi enclosed',show(r,1))
ell=['0 1 0 0 65536 0 0','0 0 1 0 0 65536 0','0 0 0 1 0 0 65536','1 0 0 1 0 0 65536']
c,a=2.,1. # prolate, exact by 1-D quadrature of H^2 dA
import numpy as np
x,w=np.polynomial.legendre.leggauss(400);th=(x+1)*math.pi/2;q=np.sqrt(a*a*np.cos(th)**2+c*c*np.sin(th)**2)
H=(a*c/q**3+c/(a*q))/2; ref=float((H*H*2*math.pi*a*np.sin(th)*q*w).sum()*math.pi/2)
r=cert('ell',ell,[nodejob(1,[D])],0);s,lo,hi=r[1]['nodes'][0];print('  ellipsoid 1,1,2:',float(lo),ref,float(hi));assert lo<=ref<=hi
# 2 reference numerics inside the enclosures; two degrees give overlapping enclosures
ss=[k*D//10 for k in (-1,0,1,2,3,4,5,6,7,8,9,10)]
r=cert('ref',orig,[nodejob(1,ss)]);r2=cert('ref10',orig,[nodejob(1,ss,10**10)],1,6,11)
for (s,a,b),(_,a2,b2) in zip(r[1]['nodes'],r2[1]['nodes']):
    w=rn.W(float(s),260,384)[0]*math.pi; print('2 s=%.3f ref-lo %.2e hi-ref %.2e'%(s,w-float(a),float(b)-w),'overlap',max(a,a2)<=min(b,b2)); assert max(a,a2)<=min(b,b2) and float(a)-1e-8<=w<=float(b)+1e-8
# 2b the main result file: every node against the reference
M=A.parse('out/main.txt');bad=0;k=0
for j in M.values():
    for s,a,b in j['nodes'][::5]: w=rn.W(float(s),260,384)[0]*math.pi; k+=1; bad+=not(float(a)-1e-8<=w<=float(b)+1e-8)
print('2b main run nodes outside reference:',bad,'of',k); assert bad==0
# 2c disc bound really bounds |W| on complex s? check against sample complex s with complex numerics
P=rn.surf
def Wc(s,nr=120,m=192):
    g,w=np.polynomial.legendre.leggauss(nr);r=(g+1)/2;th=np.arange(m)*2*np.pi/m;R,TT=np.meshgrid(r,th,indexing='ij');x,y=R*np.cos(TT),R*np.sin(TT);z=0*x;tot=0;ab=0
    for inv in(0,1):
        o=rn.surf(rn.J(x,z+1,z,z,z,z),rn.J(y,z,z+1,z,z,z),s,inv);d=[np.array([c.c[i]+z for c in o]) for i in range(6)];_,fx,fy,fxx,fxy,fyy=d
        n=np.cross(fx,fy,axis=0);g2=(n*n).sum(0);dt=lambda a,b:(a*b).sum(0)
        F=(dt(fy,fy)*dt(fxx,n)-2*dt(fx,fy)*dt(fxy,n)+dt(fx,fx)*dt(fyy,n))**2/4/g2**2.5*R*w[:,None]/2*2*np.pi/m; tot+=F.sum();ab+=abs(F).sum()
    return abs(tot),ab
for i in(1,8,12,23,27):
    c,rr,B=float(M[i]['c']),float(M[i]['r']),float(M[i]['B']);v=max(Wc(c+rr*np.exp(1j*t))[1] for t in np.linspace(0,math.pi,9)); print('2c disc',i,'max int|F| on circle %.1f <= B %.1f'%(v,B)); assert v<=B
# 3 crease: (X,Y,(1-2s)Z) flattens at s=1/2
cr=['0 1 0 0 65536 0 0','0 0 1 0 0 65536 0','0 0 0 1 0 0 65536','1 0 0 1 0 0 -131072']
r=cert('crease',cr,[f'1 {D//2} {D//1000} 0 0 {2*10**12}',nodejob(2,[D//2]),f'3 {D//4} {D//100} 0 0 {2*10**12}'],0)
print('3 crease disc at 1/2:',show(r,1),'\n  node at 1/2:',show(r,2),'\n  disc at 1/4:', 'bad' not in r[3]); assert 'bad' in r[1] and 'bad' in r[2] and 'bad' not in r[3]
# 4 the same path reversed: s -> 1-s
Cf={}
for l in co: Cf.setdefault(tuple(l[1:4]),{})[int(l[0])]=[int(x) for x in l[4:]]
rev=[]
for e,d in Cf.items():
    g=lambda k:d.get(k,[0]*3); lin=[lambda i:g(1)[i]+g(2)[i]+g(3)[i],lambda i:-(g(1)[i]+2*g(2)[i]+3*g(3)[i]),lambda i:g(2)[i]+3*g(3)[i],lambda i:-g(3)[i]]
    rev+=[' '.join([str(k),*e,*[str(f(i)) for i in range(3)]]) for k,f in enumerate(lin)]
jobs=[]
for l in open('jobs.txt'):
    v=list(map(int,l.split()))
    if v[0] in (5,12,20): v[1]=D-v[1]; v[4:4+v[3]]=[D-s for s in v[4:4+v[3]]]; jobs.append(' '.join(map(str,v)))
r=cert('rev',rev,jobs)
for i in (5,12,20):
    j=r[i];h=[int(l.split()[1]) for l in open('plan.txt') if int(l.split()[0])==i][0]
    assert all(max(a,p)<=min(b,q) for (_,a,b),(_,p,q) in zip(j['nodes'],M[i]['nodes']))
    w=A.check(j['c'],A.Fr(h,D),j['r'],j['B'],j['nodes'],False); print('4 reversed, interval',i,'sup W\' bound',float(w),'accepted',w<0); assert w>=0
# 5 halfway surface with a changed sign
j1=open('jobs.txt').readline().strip(); h=int(open('plan.txt').readline().split()[1])
for psi in(2,3):
    v=j1.split(); v[-2]=str(10**13); v[-1]=str(2*10**13)   # coarse tolerances: these surfaces are wild
    r=cert(f'psi{psi}',orig,[' '.join(v),nodejob(2,[0],10**13)],psi,6,12); print('5 psi variant',psi,flush=True);print('  ','node s=0:',show(r,2))
    if 'bad' in r[1]: print('   disc job',r[1]['raw'][-90:])
    else: w=A.check(r[1]['c'],A.Fr(h,D),r[1]['r'],r[1]['B'],r[1]['nodes'],True); print('   bound of W\'/s',float(w),'accepted',w<0); assert w>=0
# 6 tampered result files / plans
def run(txt,plan):
    import io,contextlib; open(f'{T}/m','w').write(txt); open(f'{T}/p','w').write(plan)
    with contextlib.redirect_stdout(io.StringIO()): return A.main(f'{T}/p',f'{T}/m',False)
txt=open('out/main.txt').read();plan=open('plan.txt').read()
assert run(txt,plan)==(True,True,True)
L=txt.splitlines(); no12=[l for l in L if not l.startswith('JOB 12 ')]; v=run('\n'.join(no12),plan); print('6 job 12 removed:',v); assert not v[0] and not v[1]
w12=[l for l in L if l.startswith('JOB 12 ')][0].split(); i=w12.index('DISC'); w12[i+1]=str(int(w12[i+1])*100); v=run('\n'.join(no12+[' '.join(w12)]),plan); print('  disc bound times 100:',v); assert not v[1]
v=run(txt,'\n'.join(l for l in plan.splitlines() if not l.startswith('7 '))); print('  plan with a gap:',v); assert not v[1]
print('ALL GEOMETRY TESTS PASSED')
