exec(open('common.py').read())
P,F=mesh(6); S=psi(P); M=mono(P)
from itertools import product
rows=[]
for el in (-60,-30,0,30,60,90):
  for az in range(0,360,15):
    e,a=np.radians(el),np.radians(az); u=np.array([np.cos(e)*np.cos(a),np.cos(e)*np.sin(a),np.sin(e)])
    proj=S@u; off=np.linalg.norm(S-np.outer(proj,u),axis=1); hit=proj[(off<0.05)&(proj>0)]
    r=hit.max() if len(hit) else 0.0
    for gap in (0.3,1.0):
        p=(r+gap)*u; dist=np.linalg.norm(S-p,axis=1).min()
        if dist<0.2: continue
        d=-p/(p@p); v,A=vol(mob(S,d),F); rows.append((v,el,az,gap,r,dist))
rows.sort()
for x in rows[:5]+rows[-5:]: print(x)
