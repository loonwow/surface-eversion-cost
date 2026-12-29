"""Find four-sheet points of the flip surfaces using only arithmetic mod primes. 29 Dec 2026, Claude; not reviewed by a person.
Primes p = 11 mod 12: sqrt3 lies in F_p and i does not, so z = a+bi runs over F_{p^2} and conjugation behaves as usual.
Every one of the p^2 parameter points is mapped into F_p^3 (z = infinity and points where the formula divides by zero mod p are left out); we then look for points hit 4 or more times.
usage: python3 primes.py centre | path | control      (needs numpy)"""
import sys, os, random, time, numpy as np
from fractions import Fraction as Fr
HERE=os.path.dirname(os.path.abspath(__file__))
C=np.load(HERE+"/../fit/certify_cubic/cubic.npz")["C"]          # (3 powers of s, 36 monomials, 3 components), exact binary fractions
MON=[(i,j,k) for k in (0,1) for i in range(6) for j in range(6-i) if i+j+k<=5]
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def primes(start): 
    n=start
    while True:
        if n%12==11 and isprime(n): yield n
        n+=1
def red(q,p): q=Fr(q); return q.numerator*pow(q.denominator,-1,p)%p      # ZeroDivision-type error = bad prime
def inv_all(x,p):                                                        # x^(p-2) elementwise; 0 -> 0
    r=np.ones_like(x); b=x.copy(); e=p-2
    while e:
        if e&1: r=r*b%p
        b=b*b%p; e>>=1
    return r
def images(p,h=(0,0,0),s=Fr(0),root=1):
    """all images Psi(z) + h + s C1 + s^2 C2 + s^3 C3 mod p. Returns (keys, a, b) for points where it is defined."""
    s3=next(x for x in range(p) if x*x%p==3); s3=s3 if root==1 else p-s3
    g=np.arange(p,dtype=np.int64); a=np.repeat(g,p); b=np.tile(g,p)
    mul=lambda x,y:((x[0]*y[0]-x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    add=lambda *t:(sum(v[0] for v in t)%p,sum(v[1] for v in t)%p)
    sc=lambda k,x:(k*x[0]%p,k*x[1]%p)
    z=(a,b); one=(np.ones_like(a),0*a); z2=mul(z,z); z3=mul(z2,z); z4=mul(z2,z2); I=(0*a,one[0]); half=(p+1)//2
    D=add(z4,sc(2*s3,z2),sc(p-1,one))
    P3=add(mul(I,sc(half,add(z4,one))),sc(half,D))
    Ph=[mul(I,add(z3,sc(p-1,z))), add(z3,z), P3]
    E=add(one,sc(2*s3,z2),sc(p-1,z4))
    Q=add(sc(red(Fr(1,4),p),E),mul(I,sc(half,add(z4,one))),sc(red(Fr(1,4),p),D))     # Ph.Ph = D*Q
    conj=lambda x:(x[0],(-x[1])%p)
    Db=conj(D)
    A=[mul(v,Db)[0] for v in Ph]                                          # Re(Ph conj D)
    Cc=(mul(Q,Db)[0]+sum(v[0]*v[0]+v[1]*v[1] for v in Ph))%p*half%p
    ic=inv_all(Cc,p); F=[(A[k]*ic+red(h[k],p))%p for k in range(3)]
    ok=Cc!=0
    if s:
        n=(a*a+b*b)%p; d=(1+n)%p; idn=inv_all(d,p); ok&=d!=0
        x=2*a*idn%p; y=2*b*idn%p; w=(1-n)*idn%p
        def powers(v):
            r=[one[0]]
            for _ in range(5): r.append(r[-1]*v%p)
            return r
        px,py,pz=powers(x),powers(y),powers(w)
        co=[[red(sum(s**(m+1)*Fr(float(C[m,j,k])) for m in range(3)),p) for k in range(3)] for j in range(len(MON))]
        for j,(i1,i2,i3) in enumerate(MON):
            if not any(co[j]): continue
            mo=px[i1]*py[i2]%p*pz[i3]%p
            for k in range(3):
                if co[j][k]: F[k]=(F[k]+co[j][k]*mo)%p
    key=(F[0]*p+F[1])*p+F[2]
    return key[ok],a[ok],b[ok]
def multiple(p,atleast=4,**kw):
    key,a,b=images(p,**kw); u,c=np.unique(key,return_counts=True)
    return [((int(k)//(p*p),int(k)//p%p,int(k)%p),int(n),[(int(x),int(y)) for x,y in zip(a[key==k],b[key==k])]) for k,n in zip(u[c>=atleast],c[c>=atleast])], int((c==3).sum())
def reconstruct(r,M):
    """the fraction n/d = r mod M with |n|,d <= sqrt(M/2), or None"""
    from math import isqrt,gcd
    B=isqrt(M//2); r0,r1,t0,t1=M,r%M,0,1
    while r1>B: q=r0//r1; r0,r1=r1,r0-q*r1; t0,t1=t1,t0-q*t1
    if t1==0 or abs(t1)>B or gcd(r1,abs(t1))!=1: return None
    return Fr(r1,t1)
def pick(found):
    """several four-fold points: the extra ones lie on two planes through one axis. Take the point on both commonest planes."""
    from collections import Counter
    if not found: return None
    hx=Counter(f[0][0] for f in found).most_common(1)[0][0]; hy=Counter(f[0][1] for f in found).most_common(1)[0][0]
    sel=[f for f in found if f[0][0]==hx and f[0][1]==hy]
    return sel[0] if len(sel)==1 else None
def recover(h,start,maxp=12,verbose=False):
    M,res,prev,used,log=1,[0,0,0],None,[],[]
    g=primes(start)
    while len(used)<maxp:
        p=next(g)
        try: found,_=multiple(p,h=h)
        except ValueError: log.append(f"{p}: bad prime (divides a hidden denominator)"); continue
        f=pick(found)
        if f is None: log.append(f"{p}: {len(found)} four-fold points, no clear centre, skipped"); continue
        pt,n,_=f; inv=pow(M,-1,p)
        res=[res[k]+M*((pt[k]-res[k])*inv%p) for k in range(3)]; M*=p; used.append(p)
        now=[reconstruct(r,M) for r in res]
        log.append(f"{p}: {len(found)} four-fold points, centre {pt} -> guess {[str(v) for v in now]}")
        if None not in now and now==prev: return now,used,log
        prev=now
    return None,used,log
def mode_centre():
    random.seed(29)
    for H in (10,1000,10**6,10**12):
        h=[Fr(random.randint(-H,H),random.randint(1,H)) for _ in range(3)]
        for start in ([11] if H==10 else [])+[500]:
            t=time.time(); got,used,log=recover(h,start)
            print(f"\nhidden centre {[str(v) for v in h]} (size up to {H}), primes from {start}")
            for l in log: print("   ",l)
            print(f"  recovered: {got==h} with {len(used)} primes, the last one only confirming; {time.time()-t:.1f}s")
    print("\nDirect route: the four preimages are the roots of D(z)=z^4+2 sqrt3 z^2-1, where A=0, so the point IS the centre. One step, no primes.")
def sweep(s,ps,root=1):
    tot=[]; tri=0
    for p in ps:
        found,t3=multiple(p,s=s,root=root); tri+=t3
        if found: tot.append((p,[(pt,n) for pt,n,_ in found]))
    return tot,tri
def take(start,n):
    g=primes(start); return [next(g) for _ in range(n)]
def mode_path():
    ps=take(11,12)+take(500,8)+take(1500,4)
    print("primes:",ps)
    for s in (Fr(0),Fr(1,8),Fr(1,4),Fr(1,2),Fr(3,4),Fr(1)):
        for root in (1,2):
            t=time.time(); tot,tri=sweep(s,ps,root)
            print(f"s = {s}, sqrt3 choice {root}: {len(tot)} of {len(ps)} primes show a four-sheet point; triple points seen in total {tri}; {time.time()-t:.0f}s")
            for p,f in tot: print("     p =",p,f)
            sys.stdout.flush()
    print(f"sum of 1/(24p) over these primes (rough chance rate of an accidental four-fold hit): {sum(1/(24*p) for p in ps):.3f}")
def mode_control():
    """does the search see what is there, and only that? compare with a random map of the same size"""
    ps=take(11,12)+take(500,8)+take(1500,4); rng=np.random.default_rng(1); n4=n3=0
    for p in ps:
        u,c=np.unique(rng.integers(0,p**3,p*p),return_counts=True); n4+=(c>=4).sum(); n3+=(c==3).sum()
    print("random map, same sizes: four-fold",int(n4),"triple",int(n3))
    for p in ps[:12]:
        found,_=multiple(p); print(p,"Psi alone:",[(pt,n) for pt,n,_ in found])
if __name__=="__main__": {"centre":mode_centre,"path":mode_path,"control":mode_control}[sys.argv[1]]()
