"""Program 1 on the 12 broken paths. A path is refused as soon as ONE chunk of the sphere cannot be certified, so the rest of that path need not be run.
A0-A7 have the halfway shape switched off (base = round sphere), exactly as in the C programs. usage: sabbreak.py lo hi seconds"""
import sys,json,time; a=[int(x) for x in sys.argv[1:4]]; sys.path.insert(0,'..')
import numpy as np,run_all as R; from certify import geom,start,B; from multiprocessing import Pool
real=geom.psi_num_den
def off(*x): A,C=real(*x); return [t*0. for t in A],C
def main():
    J=[j for j in json.load(open('sab/jobs2.json')) if j[0]=='A' and a[0]<=j[1]<a[1]]
    for j in J:
        geom.psi_num_den=off if j[1]<8 else real; d={}; t0=time.time()
        for l in open(f'sab/A{j[1]}.txt'): w=l.split(); d[int(w[0]),tuple(map(int,w[1:4]))]=[float.fromhex(x) for x in w[4:]]
        X,Y=(np.array([d[n,m] for m in geom.MON])*geom.MASK for n in (0,1)); P=[(X+(Y-X)*(j[2]+.5)/16,(Y-X)/32*(1+1e-9))]
        tj=[1.1*np.exp(2j*np.pi*(q+.5)/10) for q in range(5)]; ch=[(fc,cu[i:i+16],cv[i:i+16],h[i:i+16]) for fc,cu,cv,h in start(32) for i in range(0,cu.size,16)]
        np.random.default_rng(1).shuffle(ch:=np.array(ch,dtype=object)); n=0; verdict='passed every chunk *** MISSED ***'
        with Pool(2) as p:
            for r in p.imap_unordered(R.work,[(tuple(c[:1])+tuple(np.asarray(x,float) for x in c[1:]),P,3.,tj,6,.2) for c in ch]):
                n+=1
                if r[5][0]: verdict='caught (refused)'; break
                if time.time()-t0>a[2]: verdict='no verdict in the time allowed'; break
            p.terminate()
        print('first A',j[1],verdict,f'after {n} of {len(ch)} chunks, {time.time()-t0:.0f} s',flush=True)
if __name__=="__main__": main()
