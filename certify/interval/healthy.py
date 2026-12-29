"""Control: Program 1 must ACCEPT the harmless first sixteenth of broken paths A0-A7 (halfway shape off), so refusals above are not blanket refusals."""
import sys,json; sys.path.insert(0,'..')
import numpy as np,run_all as R; from certify import geom,upper; real=geom.psi_num_den
def off(*x): A,C=real(*x); return [t*0. for t in A],C
geom.psi_num_den=off; P=[]
for q in range(8):
    d={}
    for l in open(f'sab/A{q}.txt'): w=l.split(); d[int(w[0]),tuple(map(int,w[1:4]))]=[float.fromhex(x) for x in w[4:]]
    X,Y=(np.array([d[n,m] for m in geom.MON])*geom.MASK for n in (0,1)); P.append((X+(Y-X)/32,(Y-X)/32*(1+1e-9)))
for q,r in enumerate(R.batch(P,3.,10,1.1,6,.2,procs=3)): print('first A',q,'first sixteenth:','REFUSED' if r is None else 'accepted, bound %.4f'%(upper(r['co'],r['tail'])[1].max()/np.pi),flush=True)
