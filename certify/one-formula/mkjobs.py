# UNTRUSTED: writes jobs.txt and plan.txt
from plan import *
import functools
n=16; D=1<<26
xi=[Fr(round(1024*math.cos(math.pi*(2*i+1)/(2*n))),1024) for i in range(n)]
R0=Rule(xi,False)
@functools.lru_cache(None)
def tl(q): return max(float(R0.tail(j,Fr(q).limit_denominator(1000))) for j in range(NJ))
sl=functools.lru_cache(None)(lambda s:-W1(s)[1])
jobs=[];plan=[];i=0
def emit(c,h,r,tol):
    global i
    i+=1; ss=[c+h*k for k in xi]; assert all(s.denominator==1 for s in map(Fr,ss))
    jobs.append(' '.join(map(str,[i,c,r,n]+[int(s) for s in ss]+[tol,220000000000]))); plan.append('%d %d'%(i,h))
def K(h): return int(h*D)//1024*1024
r=.72*disc(0.)[0];h=K(.5*r);emit(0,h,int(r*D),10**9);x=h
r=.72*disc(1.)[0];he=K(.55*r);end=(D-he)
print('ends',h/D,he/D)
while x<end:
    c=x/D+.008
    for _ in range(3):
        Rr,B=disc(c);best=None
        for f in (.6,.7,.8,.88):
            r=f*Rr;b=1.4*B(r)
            for q in map(float,np.arange(.2,.7,.05).round(3)):
                h=q*r;m=min(sl(round(min(max(t,x/D),1-he/D),4)) for t in (c-h,c-h/2,c,c+h/2,c+h))
                if b/h*tl(q)<.25*m and (best is None or h>best[0]): best=(h,r,q,m)
        h=best[0];c=x/D+h
    hi=K(h);ci=x+hi
    emit(ci,hi,int(best[1]*D),10**9 if c<.27 else 3*10**9);x=ci+hi
    print(i,'c=%.4f h=%.4f r=%.4f q=%.2f slope=%.2f'%(ci/D,h,best[1],best[2],best[3]),flush=True)
emit(D,he,int(r and .72*disc(1.)[0]*D),10**9)
open('jobs.txt','w').write('\n'.join(jobs)+'\n');open('plan.txt','w').write('\n'.join(plan)+'\n')
