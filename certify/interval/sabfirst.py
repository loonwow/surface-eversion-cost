"""Program 1 on groups of test stretches at once (they share the cell tables). usage: sabfirst.py KIND lo hi"""
import sys,json; a=sys.argv[1:]; sys.argv=['sabrun.py','x']; from sabrun import judge
sys.path.insert(0,'..'); import numpy as np,run_all as R; from certify import geom,upper
J=[j for j in json.load(open('sab/jobs2.json')) if j[0]==a[0] and int(a[1])<=j[1]<int(a[2])]; P=[]
for j in J:
    d={}
    for l in open(f'sab/{j[0]}{j[1]}.txt'): w=l.split(); d[int(w[0]),tuple(map(int,w[1:4]))]=[float.fromhex(x) for x in w[4:]]
    A,B=(np.array([d[n,m] for m in geom.MON])*geom.MASK for n in (0,1)); P.append((A+(B-A)*(j[2]+.5)/16,(B-A)/32*(1+1e-9)))
for j,r in zip(J,R.batch(P,3.,10,1.1,6,.2,procs=4)):
    u=None if r is None else float(upper(r['co'],r['tail'])[1].max()/np.pi); print('first',j[0],j[1],'bound',u and round(u,4),'estimate',round(max(j[5]),4),judge(j,u),flush=True)
