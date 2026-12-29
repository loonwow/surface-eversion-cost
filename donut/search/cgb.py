import sys; from cgrun import *
k=int(sys.argv[1]); jobs=[(p,t) for t in(4,3,5,2,6) for p in range(4)][k::4]; t00=time.time()
for p,t in jobs:
    if time.time()-t00>200: break
    t0=time.time(); W0,Ws,c,st,cl,fr,g,f=run(p,t*np.pi/8,it=2500); pickle.dump((W0,Ws,c,st,cl,p,t),open(f'cg_{p}_{t}.pkl','wb')); print(f"p{p} th {t}/8 W0 {W0:.3f} peak {Ws.max():.3f} end {Ws[-1]:.3f} {st} {cl} {time.time()-t0:.0f}s",flush=True)
