# cross-sections of F_s by a vertical plane through the axis, as polylines (ordinary numerics)
import numpy as np
from shapes import surf
def slices(s,deg,nt=500,nf=900):
    P=surf(s,nt,nf); m=np.radians(deg); u=np.array([np.cos(m),np.sin(m),0]); n=np.array([-np.sin(m),np.cos(m),0])
    h=P@n; A=P@u; Z=P[...,2]; seg=[]
    H=[h[:-1,:-1],h[1:,:-1],h[1:,1:],h[:-1,1:]];a=[A[:-1,:-1],A[1:,:-1],A[1:,1:],A[:-1,1:]];z=[Z[:-1,:-1],Z[1:,:-1],Z[1:,1:],Z[:-1,1:]]
    pts=[];ok=[]
    for i in range(4):
        j=(i+1)%4;c=H[i]*H[j]<0;t=np.where(c,H[i]/np.where(c,H[i]-H[j],1),0);pts.append((a[i]+t*(a[j]-a[i]),z[i]+t*(z[j]-z[i])));ok.append(c)
    k=sum(o.astype(int) for o in ok)
    ids=np.argwhere(k==2)
    for r,q in ids:
        e=[i for i in range(4) if ok[i][r,q]]; seg.append([(pts[i][0][r,q],pts[i][1][r,q]) for i in e])
    return seg
def chain(seg,tol=1e-9):
    from collections import defaultdict
    key=lambda p:(round(p[0],7),round(p[1],7)); g=defaultdict(list)
    for i,(p,q) in enumerate(seg): g[key(p)].append(i); g[key(q)].append(i)
    used=set(); out=[]
    for i in range(len(seg)):
        if i in used: continue
        used.add(i); c=list(seg[i])
        for end in (1,0):
            while True:
                p=c[-1] if end else c[0]; nx=[j for j in g[key(p)] if j not in used]
                if not nx: break
                j=nx[0]; used.add(j); a,b=seg[j]; o=b if key(a)==key(p) else a
                c.append(o) if end else c.insert(0,o)
        out.append(c)
    return out
if __name__=='__main__':
    for s in (0,.02,.2,.4,.6,.8,1):
        ch=[c for c in chain(slices(s,45)) if len(c)>4]
        al=np.array([p for c in ch for p in c]); mid=(al.max(0)+al.min(0))/2; sc=(al.max(0)-al.min(0)).max()/2
        with open('slice_%g.dat'%s,'w') as f:
            for c in ch:
                c=c[::max(1,len(c)//150)]+[c[-1]]
                for p in c: f.write('%.4f %.4f\n'%tuple((np.array(p)-mid)/sc))
                f.write('\n')
        print(s,[len(c) for c in ch],sc)
