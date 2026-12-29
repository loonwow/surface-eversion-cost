"""Shape data. Surfaces: f = Psi + polynomial of degree <= 5 in the point p of the sphere (basis x^i y^j z^k, k = 0,1).
Sphere charts: p = q/|q| with q = (1,u,v),(u,1,v) [each stands also for its half-turn image] and (u,v,1),(u,v,-1) with u>=0."""
import numpy as np
S3=3**.5
MON=[(i,j,k) for k in (0,1) for i in range(6) for j in range(6-i) if i+j+k<=5]
PAR=np.array([(i+j)%2 for i,j,k in MON]); MASK=np.stack([PAR==1,PAR==1,PAR==0],1).astype(float)     # exact half-turn symmetry
FACES=("x","y","z","-z")
def chart(face,u,v):
    one=u*0+1
    return {"x":(one,u,v),"y":(u,one,v),"z":(u,v,one),"-z":(u,v,-1*one)}[face]
Dp=[-1,0,None,0,1]                      # None marks 2 sqrt3
def hom(co,a,b_,s3,conj):               # sum co_k a^k b^(4-k), generic arithmetic
    pa=[1,a,a*a]; pa+= [pa[2]*a,pa[2]*pa[2]]; pb=[1,b_,b_*b_]; pb+=[pb[2]*b_,pb[2]*pb[2]]; r=0
    for k,c in enumerate(co):
        if c is None: c=s3*2.
        elif isinstance(c,tuple): c=s3*2.*c[0]+0
        if isinstance(c,complex) and conj: c=c.conjugate()
        if isinstance(c,(int,float,complex)) and c==0: continue
        r=r+pa[k]*pb[4-k]*c
    return r
def psi_num_den(face,q,rho,s3):
    """Psi = A/C. z = al/be with (al,be) = (q1+iq2, rho+q3), or (rho-q3, q1-iq2) for the lower face."""
    a,ab=q[0]+q[1]*1j,q[0]+q[1]*(-1j)
    if face=="-z": al,alb,be,beb=rho-q[2],rho-q[2],ab,a
    else: al,alb,be,beb=a,ab,rho+q[2],rho+q[2]
    # P1=i(z^3-z), P2=z^3+z, P3=(i/2)(z^4+1)+D/2 (origin shifted by 1/2), D=z^4+2s z^2-1
    P=[[0,-1j,0,1j],[0,1,0,1],None]; f=lambda c,cj:hom(c,alb if cj else al,beb if cj else be,s3,cj)
    D,Db=f(Dp,0),f(Dp,1); Ph=[f(P[0],0),f(P[1],0),f([.5j,0,0,0,.5j],0)+D*.5]; Pb=[f(P[0],1),f(P[1],1),f([.5j,0,0,0,.5j],1)+Db*.5]
    A=[(p*Db+pb*D)*.5 for p,pb in zip(Ph,Pb)]
    # P.P = D*Q: original P.P = -(z^3-z)^2+(z^3+z)^2-(z^4+1)^2/4 = 4z^4-(z^4+1)^2/4 = -D*E/4, E=z^4-2s z^2-1; shift adds D P3o + D^2/4
    Q=lambda cj:f([1,0,None,0,-1],cj)*.25+f([.5j,0,0,0,.5j],cj)+f(Dp,cj)*.25
    Cc=(Q(0)*Db+Q(1)*D+(Ph[0]*Pb[0]+Ph[1]*Pb[1]+Ph[2]*Pb[2])*2.)*.25
    return A,Cc
def harm_to_mono(L):
    from flow import Grid
    g=Grid(L,20,40); x=np.sin(g.th)*np.cos(g.ph);y=np.sin(g.th)*np.sin(g.ph);z=np.cos(g.th)
    M=np.stack([x**i*y**j*z**k for i,j,k in MON],1); return np.linalg.lstsq(M,g.B[0],rcond=None)[0]
def jets_fd(*a): raise NotImplementedError
class FloatGrid:
    """plain floating quadrature (not rigorous), n Gauss points per direction and face"""
    def __init__(s,n):
        import jets
        x,w=np.polynomial.legendre.leggauss(n); s.d=[]
        for fc in FACES:
            u,wu=(x,w) if fc in "xy" else ((x+1)/2,w/2)
            uu,vv=[t.ravel() for t in np.meshgrid(u,x,indexing="ij")]; s.d.append((np.outer(wu,w).ravel(),)+jets.basis_float(fc,uu,vv))
    def W(s,c):
        c=c*MASK; T=0; mj=9; A=0
        for w,psi,B,ar in s.d:                   # psi (6,3,N) order 1,u,v,uu/2,uv,vv/2
            f=psi+np.einsum("dnk,kj->djn",B,c); fu,fv,a,b,d=f[1],f[2],2*f[3],f[4],2*f[5]
            N=np.cross(fu.T,fv.T).T; J2=(N*N).sum(0); num=(a*N).sum(0)*(fv*fv).sum(0)-2*(b*N).sum(0)*(fu*fv).sum(0)+(d*N).sum(0)*(fu*fu).sum(0)
            T+=2*np.sum(w*num**2/4/J2**2.5); A+=2*np.sum(w*J2**.5); mj=min(mj,(J2**.5/ar).min())
        return T/np.pi,mj/(A/4/np.pi)
