import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
"""Reviewer's test: rebuild the program with VALID but bad changes (worse guess p, fatter model, coarse output unit). A sound program must still enclose
the truth; each change makes one error term, normally hidden behind the others, the only protection. usage: test_perturbed.py DIR"""
import sys,os,subprocess,math,tempfile
DIR=sys.argv[1]; T=tempfile.mkdtemp(); D=1<<26; bad=[]
src=open(DIR+'/src/main.rs').read(); tm=open(DIR+'/src/tm.rs').read()
ident=lambda k:[f'{k} 1 0 0 65536 0 0',f'{k} 0 1 0 0 65536 0',f'{k} 0 0 1 0 0 65536']
def build(name,reps):
    s=src
    for o,n in reps: assert s.count(o)>=1,(name,o); s=s.replace(o,n)
    d=f'{T}/{name}'; os.makedirs(d); open(d+'/main.rs','w').write(s); open(d+'/tm.rs','w').write(tm)
    subprocess.run(['rustc','--edition','2021','-C','opt-level=2','-C','overflow-checks=on','-o',d+'/cert',d+'/main.rs'],check=True,capture_output=True); return d
def run(d,co,s,tol,psi=0):
    open(d+'/c','w').write('\n'.join(co)+'\n'); open(d+'/j','w').write(f'1 0 0 1 {s} {tol} 0\n')
    if os.path.exists(d+'/o'): os.remove(d+'/o')
    p=subprocess.run([d+'/cert',d+'/c',d+'/j',d+'/o',str(psi),'6','10','1'],capture_output=True,text=True); return open(d+'/o').read().split(),p.stderr
def ellW(c,n=20000):
    t=0
    for i in range(n):
        th=(i+.5)*math.pi/n;q=math.sqrt(math.cos(th)**2+c*c*math.sin(th)**2);t+=((c/q**3+c/q)/2)**2*2*math.pi*math.sin(th)*q
    return t*math.pi/n
def ck(name,d,unit=2.**-60,tol=10**16):
    for sh,co,ref in(('sphere',ident(1),4*math.pi),('ellipsoid',ident(0)+['1 0 0 1 0 0 65536'],ellW(2.))):
        w,_=run(d,co,D,tol); ok='NODES' in w
        if ok: i=w.index('NODES'); a,b=int(w[i+3])*unit,int(w[i+4])*unit; ok=a<=ref+1e-6 and ref-1e-6<=b
        print('ok   ' if ok else 'FAIL ',name,sh,'%.5f %.5f %.5f'%(a,ref,b) if 'NODES' in w else 'refused'); ok or bad.append(name+' '+sh)
P='let Some(p) = guess_rsqrt(&g, n) else'
ck('plain',build('plain',[]))
ck('p 2% too small',build('small',[(P,'let Some(p) = guess_rsqrt(&g, n).map(|p| { let mut q = p.scale(1003, 10); q.e = 0; q }) else')]))
ck('p 2% too big',build('big',[(P,'let Some(p) = guess_rsqrt(&g, n).map(|p| { let mut q = p.scale(1045, 10); q.e = 0; q }) else')]))
F='// F0 = M^2 p^5'
ck('F0 + 1/16 +- 1/16',build('fat',[(F,'let f0 = f0.add(&T::cst(1, 4)).widen(1, 4);')]))
ck('F0 - 1/16 +- 1/16',build('fat2',[(F,'let f0 = f0.add(&T::cst(-1, 4)).widen(1, 4);')]))
ck('output unit 1/8',build('unit',[('const QI: i32 = 60;','const QI: i32 = 3;')]),1/8,1000)
d=build('r3',[('// r <= 2^50 sqrt3 < r+1','eprintln!("SQ3 {} {} {}", r3.c[0], r3.e, r3.s);')]); _,e=run(d,ident(1),D,10**18,1)
v=[l.split() for l in e.splitlines() if l.startswith('SQ3')][0]; c,er,s=map(int,v[1:]); ok=(c-er)**2<=3*4**s<=(c+er)**2
print('ok   ' if ok else 'FAIL ','sqrt3 enclosed'); ok or bad.append('sqrt3')
print('FAILED: '+', '.join(bad) if bad else 'ALL PERTURBATION TESTS PASSED'); sys.exit(bool(bad))
