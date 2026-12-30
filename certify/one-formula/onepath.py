#!/usr/bin/env python3
"""Exact-rational last step for the one-formula path F_s, 0<=s<=1. Same argument as METHOD.md part C.
At s=0: W=16pi, W'=0 (critical halfway surface). At s=1: W=4pi, W'=0 (exactly round sphere, the minimum).
End disc: x=(1-s)/h, W=4pi+(1-s)^2 V, dW/ds=-(1-s)(2V+x dV/dx), so 2V+x V_x>0 on x in (0,1] gives W'<0."""
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import assemble as A
from fractions import Fraction as F
A.TEST=True
def endcheck(h,r,B,nodes):
    assert 0<h<r and B>=0 and all(s!=1 for s,_,_ in nodes)
    R=A.rule([(1-s)/h for s,_,_ in nodes],True)
    v=[((4*A.PLO-hi)/(1-s)**2,(4*A.PHI-lo)/(1-s)**2) for s,lo,hi in nodes]   # encloses -V
    m=[(a+b)/2 for a,b in v]; e=[(b-a)/2 for a,b in v]; assert all(x>=0 for x in e)
    p=[sum(x*l[k] for x,l in zip(m,R.Lell)) for k in range(len(R.Lell[0]))]; w=None
    for j,x0 in enumerate(R.J):
        a,b=A.shift_sup(p,x0,R.d); u=a+b+sum(x*y for x,y in zip(e,R.lam[j]))+B/r**2*R.tail(j,h/r)
        w=u if w is None else max(w,u)
    return w                                                                  # >= sup of -(2V+x V_x)
def main(res,plan):
    J=A.parse(res); iv=[]; im=[]; ok=True
    for l in open(plan):
        i,h=map(int,l.split()); h=F(h,A.D)
        if i not in J or 'bad' in J[i]: print('job %d missing or refused: %s'%(i,J.get(i,{}).get('raw','')[-150:])); ok=False; continue
        j=J[i]; assert 'TEST-SURFACE 6 ' in j['raw']; c,r=j['c'],j['r']
        w=endcheck(h,r,j['B'],j['nodes']) if c==1 else A.check(c,h,r,j['B'],j['nodes'],c==0)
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
    print('immersion for all s in [0,1]:','CERTIFIED' if I else 'REFUSED')
    print("W'(s) < 0 for all s in (0,1):",'CERTIFIED' if M else 'REFUSED')
    return I and M
if __name__=='__main__': sys.exit(not main(sys.argv[1],sys.argv[2]))
