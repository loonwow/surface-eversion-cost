exec(open('common.py').read())
import json
def data(lv):
    P,F=mesh(lv); return P,F,psi(P),mono(P)
P,F,S,M=data(6)
u=np.array([np.cos(np.radians(75)),np.sin(np.radians(75)),0]); r=(S@u)[np.linalg.norm(S-np.outer(S@u,u),axis=1)<0.05].max()
G=geom.FloatGrid(64)
def norm(X):
    a,b,c=X[F[:,0]],X[F[:,1]],X[F[:,2]]; n=np.cross(b-a,c-a); A=np.linalg.norm(n,axis=1)
    VN=np.zeros_like(X); w=np.zeros(len(X))
    for k in range(3): np.add.at(VN,F[:,k],n); np.add.at(w,F[:,k],A/6)
    VN/=np.linalg.norm(VN,axis=1)[:,None]; At=w.sum()
    return (X-w@X/At)/np.sqrt(At/(4*np.pi)), VN, w/At
def dist(a,b):
    return float(np.sqrt(np.sum((a[2]+b[2])/2*(((b[0]-a[0])*(a[1]+b[1])/2).sum(1))**2)))
def walk(fun,ts):
    X=[norm(S+M@fun(t)) for t in ts]; return np.r_[0,np.cumsum([dist(X[i],X[i+1]) for i in range(len(ts)-1)])].tolist()
ts=np.linspace(0,4,161)
legs=dict(E=[float(G.W(leg(t))[0]) for t in ts],V=[vol(S+M@leg(t),F)[0] for t in ts],D=walk(leg,ts))
sc=np.linspace(0,1,161); cubic=dict(D=walk(cub,sc))
out=dict(legs=legs,cubic=cubic)
# bent peaks: pole on the ray at 75 degrees, gap beyond the surface
for key,gap,s0,lv in (('b1',1.0,1.0,7),('b2',0.3,0.6,8)):
    P2,F2,S2,M2=data(lv); p0=(r+gap)*u; d0=-p0/(p0@p0)
    ss=np.linspace(-s0,s0,81)
    out[key]=dict(s=ss.tolist(),V=[vol(mob(S2+M2@cub(s),(1-(s/s0)**2)**2*d0),F2)[0] for s in ss],E=[float(G.W(cub(s))[0]) for s in ss],p0=p0.tolist(),s0=s0,
      V7=None)
    print(key,out[key]['V'][40],max(out[key]['V']),min(out[key]['V']))
    del P2,F2,S2,M2
json.dump(out,open('curves.json','w'))
print('dist legs',legs['D'][-1],'cubic s=1',cubic['D'][-1],'E legs',legs['E'][0],max(legs['E']),legs['E'][-1],'V',legs['V'][0],legs['V'][-1])
# direction at the join: normal speeds at the halfway shape, shift and size change removed
x0=norm(S); h=1e-4
def vel(c): 
    a=norm(S+h*(M@c)); b=norm(S-h*(M@c)); return (((a[0]-b[0])/(2*h))*x0[1]).sum(1)
a=vel(C[0]); b=vel((N[1]-N[0])); w=x0[2]
cos=np.sum(w*a*b)/np.sqrt(np.sum(w*a*a)*np.sum(w*b*b)); print('cos',cos,'angle deg',np.degrees(np.arccos(cos)))
