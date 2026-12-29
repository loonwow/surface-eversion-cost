import sys,os,shutil,subprocess,re
from concurrent.futures import ThreadPoolExecutor
B='/tmp/x/B'; M=[ # name, file, old, new
('R1 norm: truncation loss of the coefficients not counted','src/tm.rs','1 + nc as i64 } else','1 } else'),
('R2 mul: terms above the degree cap dropped silently','src/tm.rs','e += ra[p] * rb[q]; } }','if n > 99 { e += ra[p] * rb[q]; } } }'),
('R3 inverse: d/(1-d) replaced by d/2','src/main.rs','let rel = (d << Q) / ((1 << Q) - d) + 1;','let rel = d / 2 + 1;'),
('R4 a cell is dropped: chart 3 starts at m in [0,1/2]','src/main.rs','c(3, 1, 0, 1, 0)]','c(3, 1, 0, 2, 0)]'),
('R5a sqrt3 off by 2^-20 relative','src/main.rs','T::cst(r as i64, 50)','T::cst(r as i64 + (1 << 30), 50)'),
('R5b sqrt3 off by 2^-40','src/main.rs','T::cst(r as i64, 50)','T::cst(r as i64 + 1024, 50)'),
('R6 integrand: 2F(Pxy.n) with factor 1','src/main.rs','dot(r3(xy), nr, n), n).scale(2, 0))','dot(r3(xy), nr, n), n))'),
('R7 node: (1-t)^(-5/2) factor ignored','src/main.rs','let ex = up(hi, kap);','let ex = up(hi, kap) * 0;'),
('R8 node: model error of F0 not integrated','src/main.rs','let er = (f0.e as i128) << 22;','let er = f0.e as i128;'),
('R9 disc: immersion sum G keeps only k=1','src/main.rs','gsum += up(','gsum += if k > 1 { 0 } else { 1 } * up('),
('R10 disc: radius halved','src/main.rs','(r as i128) << (Q - SB)','(r as i128) << (Q - SB - 1)'),
('R11 disc: area factor 4 too small','src/main.rs','shift_up(x, -(c.kx + c.ky)) ','shift_up(x, -(c.kx + c.ky + 2)) '),
('R12 disc: factor 1/p omitted','src/main.rs','up(up(up(ms, ms)?, ip)?, i)?','up(up(up(ms, ms)?, one + 0 * ip)?, i)?'),
('R13 disc: recentring 3c Q3 -> 2c Q3','src/main.rs','g(3).scale(3 * s, SB).add(&g(2).scale(2, 0))','g(3).scale(2 * s, SB).add(&g(2).scale(2, 0))'),
('R14 disc: half sphere not doubled','src/main.rs','DISC {} cells {}", 2 * b','DISC {} cells {}", b'),
('R15 node: ceil of hi replaced by floor','src/main.rs','(lo.max(0), hi + 1)','(lo.max(0), hi)'),
('P1 T_J omitted','assemble.py','+B*R.tail(j,q))',')'),
('P2 r instead of h/r','assemble.py','q=h/r','q=h'),
('P3 node errors omitted','assemble.py','+sum(x*y for x,y in zip(e,R.lam[j]))',''),
('P4 s=0 disc: B/r^2 -> B','assemble.py','B=B/r**2;',''),
('P5 tail k>60 omitted','assemble.py','return t+q**K*((La+2+K)/(1-q)+q/(1-q)**2)','return t'),
('P6 subinterval remainder omitted','assemble.py','dk*=d; r+=abs(c)*dk','dk*=d; r+=0'),
('P7 s=0 operator 2p+xp\' -> p+xp\'','assemble.py','(2+k)*c','(1+k)*c'),
('P8 coverage: gap test removed','assemble.py','if a>x: return False','if a>x: pass'),
('P9 refused jobs accepted if covered','assemble.py',"print('job',i,'missing or refused',J.get(i,{}).get('raw','')[-120:]); ok=False; continue",'continue'),
]
tg=open(B+'/w/tg.py').read(); a=tg.index('# 5 halfway'); b=tg.index('# 6 tampered'); tg=tg[:a]+tg[b:]
def run(i):
    name,f,o,n=M[i]; d=f'{B}/w/m{i}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d+'/out')
    for x in('src','tests'): shutil.copytree(f'{B}/{x}',f'{d}/{x}',ignore=shutil.ignore_patterns('tmp'))
    for x in('assemble.py','jobs.txt','plan.txt','cert'): shutil.copy(f'{B}/{x}',d)
    t=open(f'{d}/{f}').read(); assert t.count(o)==1,(name,t.count(o)); open(f'{d}/{f}','w').write(t.replace(o,n))
    open(d+'/tests/tg.py','w').write(tg.replace(B,d)); ta=open(d+'/tests/test_arith.py').read().replace(B,d); open(d+'/tests/test_arith.py','w').write(ta)
    old=open(B+'/out/main.txt').read().splitlines(); res=[]
    sh=lambda c,t:subprocess.run(c,capture_output=True,text=True,timeout=t,cwd=d)
    if f.startswith('src'):
        r=sh('rustc --edition 2021 -C opt-level=3 -C target-cpu=native -C overflow-checks=on -C codegen-units=1 -o cert src/main.rs'.split(),300); assert r.returncode==0,r.stderr
        j=[l for l in open(B+'/jobs.txt') if l.split()[0] in('1','12')]; open(d+'/j','w').writelines(j)
        try:
            sh(['./cert','/tmp/x/coeffs.txt','j','o','1','6','14','1'],600); new=open(d+'/o').read().splitlines()
        except subprocess.TimeoutExpired: new=[]
        old=[l for l in old if l.split()[1] not in('1','12')]+new
    open(d+'/out/main.txt','w').write('\n'.join(old)+'\n')
    def t(c,to):
        try: r=sh(c,to); return 'pass' if r.returncode==0 else 'CAUGHT ('+([l for l in (r.stdout+r.stderr).splitlines() if l.strip()] or ['?'])[-1][:110]+')'
        except subprocess.TimeoutExpired: return 'CAUGHT (timeout)'
    P=sys.executable
    fin=sh([P,'-I','assemble.py','plan.txt','out/main.txt'],300); fin=(fin.stdout.splitlines() or ['crash'])[-1]
    s=f'{name}\n   program says: {fin}\n   arith: '+(t([P,'tests/test_arith.py'],300) if f.startswith('src') else 'n/a')+'\n   geometry: '+t([P,'tests/tg.py'],900)+'\n   extra: '+t([P,'tests/test_extra.py',d],600)
    print(s,flush=True); shutil.rmtree(d+'/tests/tmp',ignore_errors=True)
if __name__=='__main__':
    sel=[int(x) for x in sys.argv[1:]] or range(len(M))
    with ThreadPoolExecutor(2) as ex: list(ex.map(run,sel))
    print('DONE')
