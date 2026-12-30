import sys
arg=sys.argv[1:]
from one import *
def curve(b,c,k,T,B=None):
    v=[]
    for s in T:
        q=1-s*s; u=b*s; v.append(comb([q,q*u,q*u*u,q*u**3,c*s**k]))
    return v
if __name__=='__main__':
    T=np.linspace(0,1,51); m=(T[1:]+T[:-1])/2
    for b in map(eval,arg[0].split(',')):
      for k in (3,5):
        for c in (.5,1,2,3,4,6,8):
            v=curve(b,c,k,T); e=np.array([x[0] for x in v]); d=np.diff(e)/np.diff(T)
            r=d/(m*(1-m)); 
            if r.max()<0: print('b',round(b,3),'k',k,'c',c,'worst slope/(s(1-s)) %.2f at %.2f; steepest %.1f; end slope %.2f'%(r.max(),m[r.argmax()],d.min(),d[-1]),[round(float(x),1) for x in e[::5]],flush=True)
