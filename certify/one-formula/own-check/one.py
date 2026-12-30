import sys; sys.argv=['x','90']
from end import *
B=np.array([[0,1,0],[1,0,0],[0,0,-1.]])
Q1=tgt(B)
def comb(ws): # weights for Psi,C1,C2,C3,Q
    return val([[sum((ws[j]*ch[i][j][c] for j in range(1,4)),ws[0]*ch[i][0][c])+ws[4]*Q1[i][c] for c in range(3)] for i in (0,1)])
if __name__=='__main__':
    T=np.linspace(0,1,41)
    for c in (3,6,8,10,12,14,17,25):
        w=[comb([1-t,1-t,1-t,1-t,t*c]) for t in T]; e=[x[0] for x in w]
        print('LINE yx c',c,'max %.4f maxstep %.4f'%(max(e),max(np.diff(e))),[round(float(x),2) for x in e[::4]])
    for k in (1,3,5):
      for be in (.7,1,1.3):
        for c in (.5,1,2,4,8,12,20,40,80):
            v=[]
            for s in T:
                q=1-s*s; b=be*s
                v.append(comb([q,q*b,q*b*b,q*b**3,c*s**k])[0])
            d=np.diff(v); ok=d.max()<0
            print('k',k,'beta',be,'c',c,'max %.4f maxstep %.4f at %.3f'%(max(v),d.max(),T[d.argmax()]),'FALLS' if ok else '')
