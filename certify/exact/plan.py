import os; os.chdir(os.path.dirname(os.path.abspath(__file__)))
# UNTRUSTED planner (floats allowed): writes jobs.txt and plan.txt. Everything it chooses is checked by cert + assemble.py
import sys,math,numpy as np
sys.path[:0]=['.','.','tests']
import ref_numeric as rn
from explore import PP,shift,gM
from assemble import Rule,Fr,NJ
n=16; D=1<<26
xi=[Fr(round(1024*math.cos(math.pi*(2*i+1)/(2*n))),1024) for i in range(n)]
R0,Rz=Rule(xi,False),Rule(xi,True)
def disc(s):
    S=[(gM(shift(P[...,::3,::4],s)),w[::3,::4]*12) for P,w in PP]
    lo,hi=0,.2
    for _ in range(14):
        m=(lo+hi)/2
        if all((g[0]>sum(abs(g[k])*m**k for k in range(1,13))).all() for (g,M),w in S): lo=m
        else: hi=m
    def B(r): return sum((sum(abs(M[k])*r**k for k in range(16))**2/4/(g[0]-sum(abs(g[k])*r**k for k in range(1,13)))**2.5*w).sum() for (g,M),w in S)
    return lo,B
W=lambda s: rn.W(s,120,128)[0]*math.pi
_g=np.linspace(-.02,1.04,107);_d=np.gradient(np.array([W(s) for s in _g]),_g)
def slope(s): return float(np.interp(s,_g,_d))
import functools
@functools.lru_cache(None)
def tl(R,q): return max(float(R.tail(j,Fr(q).limit_denominator(1000))) for j in range(NJ))
jobs=[];plan=[];x=0.;i=0
def emit(c,h,r,tol):
    global i
    i+=1; ss=[c+h*k for k in xi]; assert all(s.denominator==1 for s in map(Fr,ss))
    jobs.append(' '.join(map(str,[i,c,r,n]+[int(s) for s in ss]+[tol,220000000000]))); plan.append('%d %d'%(i,h))
Rr,B=disc(0.);r=.72*Rr;h=.55*r;hi=int(h*D)//1024*1024;emit(0,hi,int(r*D),10**9);x=hi/D;print(0,h,r)
while x<1:
    c=x+.01
    for _ in range(3):
        Rr,B=disc(c);best=None
        for f in (.6,.72,.8):
            r=f*Rr;b=1.4*B(r)
            for q in map(float,np.arange(.2,.66,.05).round(3)):
                h=q*r; sl=-max(slope(max(c-h,x)),slope(c),slope(c+h))
                if b/h*tl(R0,q)<.3*sl and (best is None or h>best[0]): best=(h,r,q,sl)
        h=best[0]; c=x+h
    hi=int(h*D)//1024*1024; ci=round(x*D)+hi; ci=ci if ci<=D else D
    emit(ci,hi,int(best[1]*D),10**9 if c<.1 else 3*10**9); x=(ci+hi)/D; print(i,'c=%.4f h=%.4f r=%.4f q=%.2f slope=%.2f'%(ci/D,h,best[1],best[2],best[3]),flush=True)
i+=1; jobs.append('%d %d 0 1 %d 1000000000 0'%(i,D,D)); plan.append('%d 0'%i)
open('jobs.txt','w').write('\n'.join(jobs)+'\n');open('plan.txt','w').write('\n'.join(plan)+'\n')
