import subprocess,sys
from fractions import Fraction as F
N=4;QL=8;IX=[(i,j) for i in range(N+1) for j in range(N+1-i)];K={m:k for k,m in enumerate(IX)}
import random; random.seed(3)
exe='./'+sys.argv[1] if len(sys.argv)>1 else './w3f'
for mode in ('up',) if len(sys.argv)>1 else ('up','near','down'):
    o=subprocess.run([exe,'nodes.txt','0','fuzz','150']+([mode] if mode!='up' else []),capture_output=True,text=True).stdout.split('\n'); bad=tot=0
    for g in range(0,len(o)-3,4):
        P={}
        for l in o[g:g+4]:
            w=l.split(); v=[F(float.fromhex(x)) for x in w[1:-2]]; P[w[0]]={(k,q):(v[2*(k*QL+q)],v[2*(k*QL+q)+1]) for k in range(len(IX)) for q in range(QL)}
        for trial in range(2):                      # exact points inside the input intervals (ends, or a random mix)
            pick=lambda I:I[random.randrange(2)]
            A={k:pick(I) for k,I in P['a'].items() if any(I)}; B={k:pick(I) for k,I in P['b'].items() if any(I)}; M={}
            for (i,p),x in A.items():
                for (j,q),y in B.items():
                    m=(IX[i][0]+IX[j][0],IX[i][1]+IX[j][1])
                    if sum(m)<=N and p+q<QL: M[K[m],p+q]=M.get((K[m],p+q),0)+x*y
            for k,x in M.items(): lo,hi=P['mul'][k]; tot+=1; bad+=not lo<=x<=hi
            y3=F(-.3)
            for k in P['a']: x=F(3,2)*A.get(k,0)+y3*B.get(k,0); lo,hi=P['lin'][k]; tot+=1; bad+=not lo<=x<=hi
    print(f"rounding {mode}: {tot} exact results tested, {bad} outside their interval")
