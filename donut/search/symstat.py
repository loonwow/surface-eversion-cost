import sys,time,collections,numpy as np
sys.dont_write_bytecode=True
import symm
rng=np.random.default_rng(int(sys.argv[1])+50); t0=time.time(); C=collections.Counter(); ex={}
# require only that a solution exists; also count tries per type
import symm as s
tr=collections.Counter()
of=s.fam
def fam(r):
    o=of(r); s.last=o; return o
s.fam=fam
while time.time()-t0<55:
    r=s.solve(rng); tau0,eps,c0,o4=s.last; typ=('rect' if tau0.real==0 else 'rhomb',eps,'c0/half/quarter'.split('/')[ (2 if o4 else int(abs(c0.real if tau0.real==0 else c0)>1e-9))],'+t/2' if tau0.real==0 and c0.imag>1e-9 else '')
    tr[typ]+=1
    if r is None: continue
    h,tau,j,eps,c,o4,T,e=r; d='rot' if np.linalg.det(T)>0 else 'refl'; k=typ+(f'j{j}',d if e<1e-6 else 'bad'); C[k]+=1; ex[k]=(np.round(h.a,3),np.round(tau,3))
print("\n".join(f"{n} {k} {ex[k]}" for k,n in C.most_common()),"\ntries",dict(tr) if sys.argv[1]=='1' else '')
