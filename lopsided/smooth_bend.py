exec(open('common.py').read())
P,F=mesh(7); S=psi(P); M=mono(P); P6,F6=mesh(6); S6=psi(P6)
u=np.array([np.cos(np.radians(75)),np.sin(np.radians(75)),0]); r=(S6@u)[np.linalg.norm(S6-np.outer(S6@u,u),axis=1)<0.05].max()
p0=(r+1)*u; d0=-p0/(p0@p0)
for s0 in (0.6,0.45):
    ss=np.linspace(-1,1,401); m=min(np.linalg.norm(S+M@cub(s)-p0/(1-(s/s0)**2)**2,axis=1).min() for s in ss if abs(s)<s0)
    print(s0,'clear',m,np.round([vol(mob(S+M@cub(s),(1-(s/s0)**2)**2*d0),F)[0] for s in np.linspace(-s0,s0,21)],3).tolist())
