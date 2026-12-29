import sys,pickle; from fast import *; from cls2 import classify
from collections import defaultdict,deque
def dbl(g,c,n=200):
    """pairs of parameter cells where the surface meets itself; returns components of the double set with their winding classes"""
    G2=G(g.M,n); X=G2.at(c); N=G2.normal(c); step=max(np.sqrt(((np.roll(X,-1,1)-X)**2).sum(0)).max(),np.sqrt(((np.roll(X,-1,2)-X)**2).sum(0)).max()); h=step
    P=X.reshape(3,-1).T; NN=N.reshape(3,-1).T; key=np.floor(P/h).astype(int); D=defaultdict(list)
    for i,k in enumerate(map(tuple,key)): D[k].append(i)
    hit={}; E=np.sqrt(((np.roll(X,-1,1)-X)**2).sum(0)).ravel()+np.sqrt(((np.roll(X,-1,2)-X)**2).sum(0)).ravel()
    for i in range(len(P)):
        k=key[i]; C=[q for a in(-1,0,1) for b in(-1,0,1) for d in(-1,0,1) for q in D.get((k[0]+a,k[1]+b,k[2]+d),())]; C=np.array(C)
        du=abs(C//n-i//n); dv=abs(C%n-i%n); far=np.maximum(np.minimum(du,n-du),np.minimum(dv,n-dv))
        dv_=P[C]-P[i]; ds=np.sqrt((dv_**2).sum(1)); m=(ds<.75*np.maximum(E[i],E[C]))&(far>8)&(abs((NN[C]*NN[i]).sum(1))<.995)
        if m.any(): hit[i]=C[m][np.argmin(ds[m])]
    M=np.zeros(n*n,bool); M[list(hit)]=True; lab=-np.ones(n*n,int); out=[]
    for s in np.flatnonzero(M):
        if lab[s]>=0: continue
        L=len(out); lab[s]=L; pos={s:(s//n,s%n)}; Q=deque([s]); cyc=set()
        while Q:
            a=Q.popleft(); u,v=pos[a]
            for du in(-2,-1,0,1,2):
                for dv in(-2,-1,0,1,2):
                    b=((u+du)%n)*n+(v+dv)%n
                    if M[b]:
                        if lab[b]<0: lab[b]=L; pos[b]=(u+du,v+dv); Q.append(b)
                        elif lab[b]==L:
                            w=((u+du-pos[b][0])//n,(v+dv-pos[b][1])//n)
                            if w!=(0,0): cyc.add(max(w,(-w[0],-w[1])))
        out.append((len(pos),sorted(cyc)))
    pr=defaultdict(int)
    for i,q in hit.items(): pr[tuple(sorted((lab[i],lab[q])))]+=1
    return out,dict(pr),step
if __name__=="__main__":
    for nm in sys.argv[1:]:
        fn,i,sg,fr,W,n1=pickle.load(open(nm,'rb')); g=G(18,144); r=pickle.load(open(fn,'rb'))[i]
        print(nm,'ends other side:',r[5][0][3],'W',W[-1])
        for q in(len(fr)//2,-1): print('  frame',q,'W %.2f'%W[q],'double-curve pieces (cells, windings):',dbl(g,fr[q])[:2],f"vol {g.info(fr[q])['vol']:+.3f}")
