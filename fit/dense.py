# dense immersion look on a finer 128-point grid
from lib import *
g=geom.FloatGrid(128)
for n in ("cubic_deg3","sparse18"):
    d=np.load(n+".npz"); C=d["C"]; r=[W(C[0]*s+C[1]*s**2+C[2]*s**3,g)+(s,) for s in np.linspace(0,1,41)]
    print(n,"128-grid: max",max(a[0] for a in r),"end",r[-1][0],"min margin",min(a[1] for a in r))
