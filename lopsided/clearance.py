exec(open('common.py').read())
P,F=mesh(6); S=psi(P); M=mono(P)
def u_(el,az): e,a=np.radians(el),np.radians(az); return np.array([np.cos(e)*np.cos(a),np.cos(e)*np.sin(a),np.sin(e)])
ss=np.linspace(-1,1,801)
surf=lambda s,legs: S+M@(leg(4*s) if (legs and s>0) else cub(s))
Xs={l:[surf(s,l) for s in ss] for l in (False,True)}
for el,az in ((0,75),(0,255),(30,255),(30,75),(0,165),(0,345)):
  u=u_(el,az); r=(S@u)[np.linalg.norm(S-np.outer(S@u,u),axis=1)<0.05].max()
  for gap in (0.3,1.0):
    p0=(r+gap)*u
    for s0 in (1.0,0.6,0.4,0.25,0.15,0.08):
        out=[]
        for l in (False,True):
            m=9
            for s,X in zip(ss,Xs[l]):
                if abs(s)<s0:
                    lam=(1-(s/s0)**2)**2
                    m=min(m,np.linalg.norm(X-p0/lam,axis=1).min())
            out.append(m)
        if min(out)>0.12: print(el,az,gap,'s0',s0,'clear cubic %.3f legs %.3f'%tuple(out),'vol',vol(mob(S,-p0/(p0@p0)),F)[0]); break
    else: print(el,az,gap,'none',out)
# mesh convergence, closer poles
P7,F7=mesh(7); S7=psi(P7)
u=u_(0,75); r=(S@u)[np.linalg.norm(S-np.outer(S@u,u),axis=1)<0.05].max()
for gap in (0.05,0.15,0.3,1.0,3):
    p0=(r+gap)*u; d=-p0/(p0@p0); print('gap',gap,'vol',vol(mob(S,d),F)[0],vol(mob(S7,d),F7)[0])
