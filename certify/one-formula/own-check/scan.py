import sys; sys.argv=['x','90']
from end import *
np.set_printoptions(precision=6,suppress=True)
print('M',repr(M)); a=(M[0,0]-M[1,1])/2;b=(M[0,1]+M[1,0])/2
print('a,b',a,b,'angle of b/a',np.degrees(np.arctan2(b,a)),'8:15',np.degrees(np.arctan2(15,8)),'hypot',np.hypot(a,b),'*65536/17',np.hypot(a,b)*65536/17,'proj on 8,15 dir',(8*a+15*b)/17*65536/17, 'with zeta', (2*(8*a+15*b)/17-M[2,2])/3*65536/17)
U_,S_,V_=np.linalg.svd(M);print('sv',S_)
def f(rad,ang,sz=1.0,tilt=0,N=21):
    c,s=np.cos(ang),np.sin(ang); m=rad*np.array([[c,s,0],[s,-c,0],[0,0,-sz]])
    if tilt: ct,st=np.cos(tilt),np.sin(tilt); m=np.array([[1,0,0],[0,ct,-st],[0,st,ct]])@m
    T=tgt(m); v=[val([[(1-t)*P1[i][c]+t*T[i][c] for c in range(3)] for i in (0,1)]) for t in np.linspace(0,1,N)]
    w=[x[0] for x in v]; return max(w),max(np.diff(w)),min(x[1] for x in v)/ (1),w
A0=np.arctan2(15,8);R0=44950*17/65536
if __name__=='__main__':
    print('base',f(R0,A0,N=41)[:3])
    for q in (.02,.05,.1,.2,.3,.4,.5,.7,1,1.5,2,3,5,10,30,100): r=f(R0*q,A0); print('size x',q,'maxW %.4f maxstep %.4f minarea %.3f'%r[:3])
    for d in (-90,-60,-50,-40,-30,-20,-10,0,10,20,30,40,50,60,90): r=f(R0,A0+np.radians(d)); print('turn',d,'maxW %.4f maxstep %.4f minarea %.3f'%r[:3])
    for d in (-60,-40,-20,-10,10,20,40,60): r=f(R0,A0,tilt=np.radians(d)); print('tilt',d,'maxW %.4f maxstep %.4f minarea %.3f'%r[:3])
