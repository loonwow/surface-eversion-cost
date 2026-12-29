"""runs the sabotage/audit jobs. usage: sabrun.py w2|w3  or  sabrun.py first [lo hi]"""
import json,subprocess,re,sys
from multiprocessing import Pool
J=json.load(open('sab/jobs2.json'))
def one(j):
    c,q,k,den,t0,s=j; r=subprocess.run(['./'+sys.argv[1],f'sab/{c}{q}.txt','0',str(k),str(k+1),str(den),'1e-6',str(0 if c=='A' and q<8 else 1)],capture_output=True,text=True).stdout
    m=re.search(r'immersed, W <= ([\d.]+) pi  \(centre \[([-\d.]+),([\d.]+)\]',r); return j,(tuple(map(float,m.groups())) if m else None),r
def judge(j,u):
    c,q,k,den,t0,s=j
    if c=='A': return 'caught (refused)' if u is None else '*** MISSED ***'
    if u is None: return 'refused (no claim made)'
    if u<max(s)-2e-3: return '*** BOUND BELOW ESTIMATE ***'
    return ('caught (says over 16pi)' if u>=16 else '*** MISSED ***') if c=='B' and max(s)>16 else 'consistent'
if __name__=="__main__":
    if sys.argv[1]=='first':
        sys.path.insert(0,'/tmp/w/certify'); import numpy as np,run_all as R; from certify import geom,upper
        J=[j for j in J if (j[0] in 'BC' if len(sys.argv)<5 else j[0]=='A' and j[1]>=8)]; a,b=(int(x) for x in sys.argv[2:4]) if len(sys.argv)>2 else (0,99)
        for j in J[a:b]:
            d={}
            for l in open(f'sab/{j[0]}{j[1]}.txt'): w=l.split(); d[int(w[0]),tuple(map(int,w[1:4]))]=[float.fromhex(x) for x in w[4:]]
            A,B=(np.array([d[n,m] for m in geom.MON])*geom.MASK for n in (0,1)); t=(j[2]+.5)/16
            r=R.batch([(A+(B-A)*t,(B-A)/32*(1+1e-9))],3.,10,1.1,6,.2,procs=2)[0]; u=None if r is None else float(upper(r['co'],r['tail'])[1].max()/np.pi)
            print('first',j[0],j[1],'bound',None if u is None else round(u,4),'estimate',round(max(j[5]),4),judge(j,u),flush=True)
    else:
        with Pool(2) as p:
            for j,u,r in p.imap(one,J): print(sys.argv[1],j[0],j[1],'bound',u and u[0],'centre',u and u[1:],'estimate',[round(x,4) for x in j[5][:3 if j[0]!='A' else 7]],judge(j,u and u[0]),flush=True)
