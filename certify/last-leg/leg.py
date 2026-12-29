#!/usr/bin/env python3
"""Exact-rational last step for the leg S_t=(1-t)P_1+tQ, 0<=t<=1: immersion on discs covering [0,1], and an upper bound of W itself.
Same argument as METHOD.md part C with the operator L = identity (|L x^k|<=1<=k+2, so Rule.tail is still valid)."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import assemble as A
from fractions import Fraction as F
A.L=lambda p,zero:p; A.TEST=True
J=A.parse(sys.argv[1]); iv=[];im=[];worst=F(0)
for l in open(sys.argv[2]):
    i,h=map(int,l.split());h=F(h,A.D)
    if i not in J or 'bad' in J[i]: sys.exit('job %d missing or refused: %s'%(i,J.get(i,{}).get('raw','')[-150:]))
    j=J[i];assert 'TEST-SURFACE 5 ' in j['raw'];c,r,B=j['c'],j['r'],j['B'];assert 0<h<r
    R=A.rule([(s-c)/h for s,_,_ in j['nodes']],False);m=[(a+b)/2 for _,a,b in j['nodes']];e=[(b-a)/2 for _,a,b in j['nodes']]
    p=[sum(x*q[k] for x,q in zip(m,R.Lell)) for k in range(R.n)];w=F(0)
    for k,x0 in enumerate(R.J):
        a,b=A.shift_sup(p,x0,R.d);w=max(w,a+b+sum(x*y for x,y in zip(e,R.lam[k]))+B*R.tail(k,h/r))
    print('t in [%.4f,%.4f]  W <= %s pi'%(max(c-h,0),c+h,A.dec(w/A.PLO)));worst=max(worst,w);iv.append((c-h,c+h));im.append((c-r,c+r))
def cov(I):
    x=F(0)
    for a,b in sorted(I):
        if a>x:return False
        x=max(x,b)
    return x>=1
ok=cov(iv) and cov(im) and worst<8*A.PLO
print('immersion on [0,1] and W < 8 pi:','CERTIFIED' if ok else 'REFUSED'); sys.exit(not ok)
