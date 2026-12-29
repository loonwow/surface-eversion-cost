import warnings,sys,time,numpy as np
from certify import *
warnings.filterwarnings("ignore")
i=int(sys.argv[1]); N=np.load(HERE+"/nodes.npz")["c"]*geom.MASK
D=N[i+1]-N[i]
for nm,a,c,RT in (("one shape",N[i+1],N[i+1],3.),("stretch 1/100",N[i]+D*.5,N[i]+D*.51,3.),("stretch 1/30",N[i]+D*.5,N[i]+D*.5333,2.)):
        t=time.time()
        try:
            co,tail,inf=piece(a,c,RT,2 if a is c else 16,1.,n0=32); up=upper(co,tail)[1].max()/np.pi
            print(i,nm,"RT",RT,"W/pi",co[0][0]/np.pi,"+-",co[0][1]/np.pi,"upper",up,"tail",tail/np.pi,inf,round(time.time()-t,1),flush=True)
        except ZeroDivisionError as e: print(i,nm,RT,e,round(time.time()-t,1),flush=True)
G=geom.FloatGrid(60); print(i,"float W at end / middle",G.W(N[i+1])[0],G.W(N[i]+D*.505)[0])
