"""Rigorous bounds for the bending energy along straight pieces f_t = f_mid + t*d, t in [-1,1], for the whole piece at once.
Method. On each square cell (centre, half-width h) the integrand F(u,v,t) is analytic. If balls show the area factor J^2 stays in the
right half plane and |F|<=M for all complex |u-u0|,|v-v0|<=DEL*h and |t|<=RT, then (i) Gauss quadrature has an explicit error bound,
(ii) W(t) is analytic in |t|<RT with |W|<=MW, so its Taylor coefficients in t follow from values on a circle, with explicit aliasing and tail
bounds. J^2 != 0 for real u,v,t is exactly the statement that every f_t is an immersion.
usage: certify.py n [pieces...]    n = cells per direction on a face (even)"""
import sys, os, time, numpy as np
from fractions import Fraction as Fr
from math import comb, factorial
os.environ.setdefault("OPENBLAS_NUM_THREADS","2")
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE]
import geom, jets
from ball import B, b, lin, U
NG=9; RHO=3.0; DEL=(RHO+1/RHO)/2*(1+1e-12)          # Bernstein ellipse |.|_sum = RHO lies in the disc of radius DEL*h
K=7
def gauss(n):
    """nodes and weights as balls: true nodes are enclosed by exact sign changes of the Legendre polynomial"""
    x,_=np.polynomial.legendre.leggauss(n); co=[Fr((-1)**k*comb(n,k)*comb(2*n-2*k,n),2**n) for k in range(n//2+1)]
    P=lambda t: sum(c*t**(n-2*k) for k,c in enumerate(co)); dP=lambda t: sum(c*(n-2*k)*t**(n-2*k-1) for k,c in enumerate(co) if n-2*k>0)
    e=Fr(1,10**15); w=[]; signs=[]
    for t in x:
        f=Fr(float(t)); assert P(f-e)*P(f+e)<0; signs.append(f)
    assert all(b_-a>3*e for a,b_ in zip(signs,signs[1:]))
    X=B(x,np.full(n,1.0001e-15)); D=B(np.zeros(n))+0.
    for k,c in enumerate(co):
        if n-2*k>0:
            p=B(np.ones(n))
            for _ in range(n-2*k-1): p=p*X
            q=float(c*(n-2*k)); D=D+p*B(np.full(n,q),np.full(n,abs(q)*3e-16))
    return X,((X*X*(-1.)+1.)*(D*D)).inv()*2.
S3=B(np.array(3**.5),np.array(3e-16))
GX,GW=gauss(NG); K=7
def st(js,key,z):
    t=[j.c.get(key,z) for j in js]; sh=z.m.shape; return B(np.stack([np.broadcast_to(x.m,sh) for x in t],-1),np.stack([np.broadcast_to(x.r,sh) for x in t],-1))
def orders(k): return [(a,c) for a in range(k+1) for c in range(k+1-a)]
def pack(face,u,v,k):
    psi,M,_=jets.basis(face,u,v,k,S3); return {key:(st(psi,key,u*0),st(M,key,u*0)) for key in orders(k)}
def start(n):
    out=[]
    for fc in geom.FACES:
        ce=(np.arange(n)*2+1.)/n-1; cu=ce if fc in "xy" else ce[ce>0]; cu,cv=[t.ravel() for t in np.meshgrid(cu,ce,indexing="ij")]; out.append((fc,cu,cv,np.full(cu.size,1./n)))
    return out                                                              # n a power of 2: centres and widths are exact doubles
def split(cu,cv,h): return np.concatenate([cu+a*h/2 for a in(-1,1) for c in(-1,1)]),np.concatenate([cv+c*h/2 for a in(-1,1) for c in(-1,1)]),np.tile(h/2,4)
def tables(fc,cu,cv,h):
    """Taylor data at the centre (orders < K) and balls for the order-K coefficients over the whole complex cell"""
    z=np.zeros(cu.size); u,v=B(cu,z),B(cv,z); (A,C),M,_=jets.basis(fc,u,v,K-1,S3,raw=True); Ci=C.inv(); psi=[a*Ci for a in A]
    re=lambda x:B(x.m.real,x.r); cen={k:(re(st(psi,k,u*0)),re(st(M,k,u*0))) for k in orders(K-1)}
    dl=DEL*h*(1+1e-12); zz=B(cu+0j,z); (Ab,Cb),Mb,_=jets.basis(fc,B(cu+0j,dl),B(cv+0j,dl),K,S3,raw=True)
    def tight(c,g):                    # coefficient k anywhere in the cell = centre value + higher terms (Taylor with remainder)
        r={}
        for k in orders(K):
            if sum(k)==K: r[k]=g.c.get(k,zz*0); continue
            x=c.c.get(k,u*0); rad=x.r+0.
            for m in orders(K):
                if m!=k and m[0]>=k[0] and m[1]>=k[1]:
                    y=(c if sum(m)<K else g).c.get(m); rad=rad+(0. if y is None else y.sup()*comb(m[0],k[0])*comb(m[1],k[1])*dl**(sum(m)-sum(k)))
            r[k]=B(x.m+0j,rad*(1+1e-11))
        return jets.Jet(r,K)
    # Psi = A/C = (phi A)/(phi C) for ANY polynomial phi; take phi close to 1/C, so that phi C stays close to 1 on the cell
    phi=jets.Jet({k:B(x.m.real) for k,x in Ci.c.items()},K-1); top=jets.Jet({k:phi.c[k] if sum(k)<K else zz*0 for k in orders(K)},K); phb=tight(phi,top)
    Ct=tight(C,Cb); E=tight(phi*C,phb*Ct).inv(); ps=[tight(phi*a,phb*tight(a,g))*E for a,g in zip(A,Ab)]
    return cen,{k:(st(ps,k,zz*0),st(Mb,k,zz*0)) for k in orders(K) if sum(k)==K}
def nodes(fc,cu,cv,h):
    N=NG; H=np.repeat(h,N*N); x=B(np.tile(np.repeat(GX.m,N),cu.size),np.tile(np.repeat(GX.r,N),cu.size)); y=B(np.tile(np.tile(GX.m,N),cu.size),np.tile(np.tile(GX.r,N),cu.size))
    nod=pack(fc,x*H+np.repeat(cu,N*N),y*H+np.repeat(cv,N*N),2); w=GW[:,None]*GW[None,:]
    return {k:(B(p.m.real,p.r),B(m.m.real,m.r)) for k,(p,m) in nod.items()},B(np.tile(w.m.ravel(),cu.size),np.tile(w.r.ravel(),cu.size))*(H*H)
def cross(a,c): return [a[1]*c[2]-a[2]*c[1],a[2]*c[0]-a[0]*c[2],a[0]*c[1]-a[1]*c[0]]
def dot(a,c): return a[0]*c[0]+a[1]*c[1]+a[2]*c[2]
def integrand(fu,fv,a,m,c):
    """(1/4) num^2 / J^5 ; a,m,c = f_uu, f_uv, f_vv.  E G - F^2 is used for J^2 through the cross product."""
    N=cross(fu,fv); J2=dot(N,N); num=dot(a,N)*dot(fv,fv)-dot(m,N)*dot(fu,fv)*2.+dot(c,N)*dot(fu,fu)
    return num*num*(J2*J2*J2.sqrt()).inv()*.25
KEY=[(1,0),(0,1),(2,0),(1,1),(0,2)]; FAC=[1.,1.,2.,1.,2.]
def comp(x): return [x[...,j] for j in range(3)]
def surf(tab,c0,d):
    """f and direction derivatives as balls: value = Psi*1 + monomials*(c0 + t d)"""
    return [([y*fa for y in comp(tab[k][0]+lin(tab[k][1].m,tab[k][1].r,c0))],[y*fa for y in comp(lin(tab[k][1].m,tab[k][1].r,d))]) for k,fa in zip(KEY,FAC)]
KM=4; MONS=orders(KM); DG=np.array([sum(k) for k in MONS]); PAIR=[(i,j,MONS.index((a[0]+c[0],a[1]+c[1]))) for i,a in enumerate(MONS) for j,c in enumerate(MONS) if sum(a)+sum(c)<=KM]
class TM:
    """Taylor model on the unit polydisc in scaled (u,v,t): polynomial c[monomial, t-power, cell] plus a remainder bound"""
    def __init__(s,c,rem): s.c=c; s.rem=rem
    def deg(s): a=abs(s.c).sum(1); return [a[DG==d].sum(0) for d in range(KM+1)]
    def sup(s): return (abs(s.c).sum((0,1))+s.rem)*(1+1e-12)
    def __add__(s,o):
        T=max(s.c.shape[1],o.c.shape[1]); p=lambda c:np.concatenate([c,np.zeros((c.shape[0],T-c.shape[1],c.shape[2]))],1) if c.shape[1]<T else c
        c=p(s.c)+p(o.c); return TM(c,(s.rem+o.rem+U*abs(c).sum((0,1)))*(1+U))
    def scale(s,k): return TM(s.c*k,(s.rem*abs(k)+U*abs(k)*abs(s.c).sum((0,1)))*(1+U))
    def __mul__(s,o):
        c=np.zeros((len(MONS),s.c.shape[1]+o.c.shape[1]-1,s.c.shape[2]))
        for i,j,k in PAIR:
            for p in range(s.c.shape[1]): c[k,p:p+o.c.shape[1]]+=s.c[i,p]*o.c[j]
        a,g=s.deg(),o.deg(); over=sum(a[d]*g[e] for d in range(KM+1) for e in range(KM+1) if d+e>KM); sa,sb=sum(a),sum(g)
        return TM(c,(over+sa*o.rem+sb*s.rem+s.rem*o.rem+1000*U*sa*sb)*(1+1e-12))            # fit copy: up to ~900 products per coefficient, t cubic
def supcell(cen,big,c0,d,h,RT):
    """Bound |integrand| on the complex cell for |t|<=RT. Returns inf where the area factor is not certified to stay in the right half plane."""
    dl=DEL*h*(1+1e-12); out=[]; tab={}
    for k in list(cen)+list(big): p,M=(cen if sum(k)<K else big)[k]; tab[k]=(p+lin(M.m,M.r,c0),lin(M.m,M.r,d))
    for key,fa in zip(KEY,FAC):
        c=np.zeros((3,len(MONS),2,h.size)); rem=np.zeros((3,h.size))
        for k,(f,g) in tab.items():
            a,e=k[0]-key[0],k[1]-key[1]
            if a<0 or e<0: continue
            mu=(comb(k[0],a)*comb(k[1],e)*fa*dl**(a+e))[:,None]
            if a+e<=KM and sum(k)<K: i=MONS.index((a,e)); c[:,i,0]+=(f.m*mu).T; c[:,i,1]+=(g.m*mu*RT).T; rem+=((f.r+g.r*RT+4*U*(abs(f.m)+abs(g.m)*RT))*mu).T
            else: rem+=((f.sup()+g.sup()*RT)*mu).T
        out.append([TM(c[j],rem[j]*(1+1e-11)) for j in range(3)])
    fu,fv,a,m,q=out; cr=lambda x,y:[x[1]*y[2]+(x[2]*y[1]).scale(-1.),x[2]*y[0]+(x[0]*y[2]).scale(-1.),x[0]*y[1]+(x[1]*y[0]).scale(-1.)]
    dt=lambda x,y:x[0]*y[0]+x[1]*y[1]+x[2]*y[2]; N=cr(fu,fv); J2=dt(N,N); num=dt(a,N)*dt(fv,fv)+(dt(m,N)*dt(fu,fv)).scale(-2.)+dt(q,N)*dt(fu,fu)
    c0_=J2.c[0,0]; lo=(2*c0_-J2.sup())-1e-12*abs(c0_); n=num.sup()
    return np.where(lo>0,n*n/(4*np.where(lo>0,lo,1.)**2.5)*(1+1e-11),np.inf)
def piece(ca,cb,RT,NT,RC,budget=.05,n0=8,hmin=2e-3):
    """Taylor coefficients (balls) of W(t) on the piece ca -> cb, t in [-1,1], and tail bound"""
    c0=(ca+cb)/2; d=(cb-ca)/2; e=8*RHO**(-2*NG)/(1-RHO**-2)*(1+1e-10); MW=quad=worst=0.; cnt=0; hm=1.
    tj=[RC*np.exp(2j*np.pi*(j+.5)/NT) for j in range(NT//2)]              # circle points; the other half by conjugation
    vals=[B(np.array(0j)) for _ in tj]; todo=start(n0)
    while todo:
        fc,cu,cv,h=todo.pop()
        if cu.size>256: q=cu.size//2; todo+=[(fc,cu[:q],cv[:q],h[:q]),(fc,cu[q:],cv[q:],h[q:])]; continue
        cen,big=tables(fc,cu,cv,h)
        with np.errstate(all="ignore"): M=supcell(cen,big,c0,d,h,RT); ok=M*(2*h)**2<=budget        # nan/inf -> not ok
        if (~ok).any():
            if h[~ok].min()/2<hmin: raise ZeroDivisionError(f"cell too small at {fc} {cu[~ok][0]:.3f},{cv[~ok][0]:.3f}")
            todo.append((fc,)+split(cu[~ok],cv[~ok],h[~ok]))
        if not ok.any(): continue
        cu,cv,h,M=cu[ok],cv[ok],h[ok],M[ok]; cnt+=cu.size; hm=min(hm,h.min()); worst=max(worst,M.max())
        MW+=(M*(2*h)**2).sum()*2; quad+=(M*2*(2*h)*h).sum()*e*2             # last factor 2: half-turn copy
        nod,w=nodes(fc,cu,cv,h); S=surf(nod,c0,d)
        for j,t in enumerate(tj):
            tb=B(np.array(t),np.array(1e-14*RC)); f=[[x+y*tb for x,y in zip(p,q)] for p,q in S]
            vals[j]=vals[j]+(integrand(*f)*w).sum()*2.
    assert all(np.isfinite(v.r) for v in vals) and np.isfinite(MW)
    MW*=1+1e-9; quad*=1+1e-9
    vals=[B(v.m,v.r+quad) for v in vals]; co=[]
    for k in range(NT):
        s=B(np.array(0.))
        for j,v in enumerate(vals):
            ph=np.exp(-2j*np.pi*k*(j+.5)/NT); x=v*B(np.array(ph),np.array(1e-14)); s=s+B(x.m.real*2,x.r*2)
        al=MW*(RC/RT)**NT/(1-(RC/RT)**NT)*RT**-k*1.0 if RC<RT else np.inf  # |a_{k+mNT}| R^(mNT) summed
        s=s*B(np.array(1/NT),np.array(1e-17))*B(np.array(RC**-k),np.array(1e-14*RC**-k)); co.append((float(s.m),float(s.r+al*(1+1e-9))))
    tail=MW*RT**-NT/(1-1/RT)*(1+1e-9)
    return co,tail,dict(MW=MW/np.pi,quad=quad/np.pi,worst=worst,cells=cnt,hmin=hm)
def upper(co,tail,lo=-1.,hi=1.,n=400):
    """max over [lo,hi] of the Taylor polynomial, by centred interval steps, plus errors; also a lower bound on the max-side list"""
    g=np.linspace(lo,hi,n+1); m=(g[1:]+g[:-1])/2; r=(hi-lo)/2/n*(1+1e-9); P=0; dP=0
    for a,_ in co[::-1]: P=P*m+a
    dP=sum(k*abs(a) for k,(a,_) in enumerate(co)); hw=r*0
    # derivative bound on each step through second derivative
    D=0
    for k in range(len(co)-1,0,-1): D=D*m+k*co[k][0]
    d2=sum(k*(k-1)*abs(a) for k,(a,_) in enumerate(co)); err=sum(e for _,e in co)+tail+1e-12
    return m,P+abs(D)*r+d2*r*r/2+err
