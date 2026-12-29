import sys,time,pickle,numpy as np
sys.dont_write_bytecode=True
from cg2 import *
PS=[np.array(p) for p in((-3.77,.26,-.03),(-5.99,-.18,3.08),(-.42,-6.39,-4.04),(.46,5.48,-2.95),(0.,0.,6.),(0.,0.,-6.))]
def run(pi,th,de=.03,mu=.03,M=30,it=1500,stopW=7.3,keep=False,r=(.04,.15)):
    g=G(M,5*M+4); f=G(M,2*(5*M+4),.01); c=g.fit(surf(g,PS[pi],de,th,*r)); c/=np.linalg.norm(c)/6; W0=f.W(c)/np.pi; fr=[c]; st='-'
    if W0<20:
        c,st=descend(g,f,c,lambda x:g.W(x,True,mu),g.pre,it,fr,maxstep=.04,stop=lambda w:w<stopW*np.pi); fr.append(c)
    Ws=np.array([f.W(x) for x in fr[::5]+[c]])/np.pi; return W0,Ws,c,st,(classify(g,c) if Ws[-1]<8 else f"vol {f.info(c)['vol']:+.2f}"),fr,g,f
if __name__=="__main__":
    k=int(sys.argv[1]); jobs=[(p,t) for t in np.arange(8)*np.pi/8 for p in range(4)][k::4]
    for p,t in jobs:
        t0=time.time(); W0,Ws,c,st,cl,fr,g,f=run(p,t); pickle.dump((W0,Ws,c,st,cl,p,t),open(f'cg_{p}_{int(round(t*8/np.pi))}.pkl','wb'))
        print(f"p{p} theta {t/np.pi:.3f}pi W0 {W0:.3f} peak {Ws.max():.3f} end {Ws[-1]:.3f} {st} {cl} {time.time()-t0:.0f}s",flush=True)
