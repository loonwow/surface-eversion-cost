import sys;sys.path.insert(0,'/tmp/x/k2')
from mine import *
pp=[]
for a,b in ((Z,O),(O,Z)):
    rr=((a*a.cj()).re()+(b*b.cj()).re()).inv();hh=a*b.cj();pp.append([2*hh.re()*rr,2*hh.im()*rr,((b*b.cj()).re()-(a*a.cj()).re())*rr])
P1=[[q[0][c]+q[1][c]+q[2][c]+q[3][c] for c in range(3)] for q in ch]
def val(f): 
    T=0;g0=9
    for P in f: de,g,_=dens(P);T+=(de*Wt).sum();g0=min(g0,(np.sqrt(g)/R*(1+R*R)**2/4).min())
    return T/np.pi,g0
om=4*R/(1+R*R)**2*Wt
M=sum(np.array([[ (P1[i][c].v[0]*pp[i][k].v[0]*om).sum()*3/4/np.pi for k in range(3)] for c in range(3)]) for i in (0,1))
print('best linear map',M.round(3).tolist(),'det',np.linalg.det(M))
U,S,V=np.linalg.svd(M);Q=U@V*np.linalg.det(M)**(1/3) if np.linalg.det(M)>0 else None
def tgt(M): return [[sum((float(M[c,k])*pp[i][k] for k in range(1,3)),float(M[c,0])*pp[i][0]) for c in range(3)] for i in (0,1)]
def seg(A,B,name):
    v=[val([[(1-t)*A[i][c]+t*B[i][c] for c in range(3)] for i in (0,1)]) for t in np.linspace(0,1,41)]
    w=[x[0] for x in v];print(name,'max W/pi',max(w),'min area ratio',min(x[1] for x in v),'end',w[-1],[round(x,2) for x in w[::5]])
seg(P1,tgt(M),'P1 -> ellipsoid')
if Q is not None: seg(P1,tgt(Q),'P1 -> round sphere'); seg(tgt(M),tgt(Q),'ellipsoid -> round')
