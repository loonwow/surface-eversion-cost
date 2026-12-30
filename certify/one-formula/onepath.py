#!/usr/bin/env python3
"""Exact-rational last step for the one-formula path F_s, 0<=s<=1. See METHOD.md, part C.
At s=0: only that W is even in s (exact symmetry). The value W(0)=16pi is NOT used; an enclosure of it is printed as a cross-check.
At s=1: W=4pi, W'=0 (exactly round sphere, the minimum)."""
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import assemble as A
from fractions import Fraction as F
def evencheck(h,r,B,nodes):
    """W(s)=g(y), y=(s/h)^2, |coef k of g|<=B (h/r)^(2k). dW/ds = s*2g'(y)/h^2. Returns (bound of 2g'/h^2 on [0,1], enclosure of W(0))."""
    assert 0<h<r and B>=0
    d={}
    for s,lo,hi in nodes:                                   # W(-s)=W(s): both enclosures hold, so intersect
        assert 0<abs(s)<=h; y=(s/h)**2; a,b=d.get(y,(lo,hi)); d[y]=(max(a,lo),min(b,hi)); assert d[y][0]<=d[y][1]
    ys=sorted(d); R=A.rule(ys,'even'); q=(h/r)**2; n=len(ys)
    m=[(d[y][0]+d[y][1])/2 for y in ys]; e=[(d[y][1]-d[y][0])/2 for y in ys]
    p=[sum(x*l[k] for x,l in zip(m,R.Lell)) for k in range(len(R.Lell[0]))]; w=None
    for j,x0 in enumerate(R.J):
        a,b=A.shift_sup(p,x0,R.d); u=a+b+sum(x*y for x,y in zip(e,R.lam[j]))+B*R.tail(j,q)
        w=u if w is None else max(w,u)
    l0=[]                                                   # Lagrange basis at y=0
    for i in range(n):
        x=F(1)
        for j in range(n):
            if j!=i: x*=-ys[j]/(ys[i]-ys[j])
        l0.append(x)
    v=sum(x*l for x,l in zip(m,l0)); La=sum(map(abs,l0))
    err=sum(x*abs(l) for x,l in zip(e,l0))+B*La*q**n/(1-q)  # y^k-I(y^k) at 0 is at most La, k>=n
    return 2*w/h**2,(v-err,v+err)
def endcheck(h,r,B,nodes):
    """x=(1-s)/h, W=4pi+(1-s)^2 V, dW/ds=-(1-s)(2V+x dV/dx), so 2V+x V_x>0 on [0,1] gives W'<0"""
    assert 0<h<r and B>=0 and all(s!=1 for s,_,_ in nodes)
    R=A.rule([(1-s)/h for s,_,_ in nodes],True)
    v=[((4*A.PLO-hi)/(1-s)**2,(4*A.PHI-lo)/(1-s)**2) for s,lo,hi in nodes]   # encloses -V
    m=[(a+b)/2 for a,b in v]; e=[(b-a)/2 for a,b in v]; assert all(x>=0 for x in e)
    p=[sum(x*l[k] for x,l in zip(m,R.Lell)) for k in range(len(R.Lell[0]))]; w=None
    for j,x0 in enumerate(R.J):
        a,b=A.shift_sup(p,x0,R.d); u=a+b+sum(x*y for x,y in zip(e,R.lam[j]))+B/r**2*R.tail(j,h/r)
        w=u if w is None else max(w,u)
    return w                                                                  # >= sup of -(2V+x V_x)
def main(res,plan,ends=None):
    J=A.parse(res); iv=[]; im=[]; ok=True; W0=None
    for l in open(plan):
        i,h=map(int,l.split()); h=F(h,A.D)
        if i not in J or 'bad' in J[i]: print('job %d missing or refused: %s'%(i,J.get(i,{}).get('raw','')[-150:])); ok=False; continue
        j=J[i]; c,r=j['c'],j['r']
        if c==0: w,W0=evencheck(h,r,j['B'],j['nodes'])
        else: w=endcheck(h,r,j['B'],j['nodes']) if c==1 else A.check(c,h,r,j['B'],j['nodes'],False)
        t="W'/s" if c==0 else "W'/(1-s)" if c==1 else "W'"
        print('s in [%.5f,%.5f]  %s <= %s  %s'%(max(c-h,0),min(c+h,1),t,A.dec(w),'ok' if w<0 else 'FAILS')); ok&=w<0
        if w<0: iv.append((max(c-h,F(0)),min(c+h,F(1))))
        im.append((c-r,c+r))
    def cov(I):
        x=F(0)
        for a,b in sorted(I):
            if a>x: return False
            x=max(x,b)
        return x>=1
    I=cov(im); M=ok and cov(iv)
    if W0: print('cross-check, not used above: W(0)/pi lies in [%s, %s], which %s 16'%(A.dec(W0[0]/A.PHI-F(1,10**9),9),A.dec(W0[1]/A.PLO,9),'contains' if W0[0]<=16*A.PHI and W0[1]>=16*A.PLO else 'DOES NOT CONTAIN'))
    if ends:
        for s,lo,hi in [x for j in A.parse(ends).values() for x in j['nodes']]:
            v=16 if s==0 else 4; assert s in (0,1)
            print('cross-check, direct integral: W(%d)/pi lies in [%s, %s], which %s %d'%(s,A.dec(lo/A.PHI-F(1,10**9),9),A.dec(hi/A.PLO,9),'contains' if lo<=v*A.PHI and hi>=v*A.PLO else 'DOES NOT CONTAIN',v))
    print('immersion for all s in [0,1]:','CERTIFIED' if I else 'REFUSED')
    print("W'(s) < 0 for all s in (0,1):",'CERTIFIED' if M else 'REFUSED')
    return I and M
if __name__=='__main__': sys.exit(not main(*sys.argv[1:4]))
