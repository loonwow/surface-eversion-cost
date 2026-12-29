from lib import *
import sys
d=np.load(sys.argv[1]+".npz"); C=d["C"]; k=d["powers"]
curve=lambda s:sum(c*s**int(p) for c,p in zip(C,k))
for n in (64,96):
    g=geom.FloatGrid(n); ss=np.linspace(0,1,401 if n==64 else 101)
    r=[W(curve(s),g) for s in ss]; w=np.array([a[0] for a in r])
    print(n,"max",w.max(),"at",ss[w.argmax()],"end",w[-1],"minimmersion",min(a[1] for a in r),"largest rise",max(0,np.diff(w).max()))
for s in (0,.001,.01,.02,.05,.1): print("s",s,(W(curve(s),geom.FloatGrid(96))[0]-16))
