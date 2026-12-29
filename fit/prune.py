exec(open("opt.py").read().split("CASES=")[0])
import time, json
MON=geom.MON
def terms(par):
    out=[];seen=np.zeros((0,108))
    for i,m in enumerate(MON):
        for j in range(3):
            if mask[i,j] and sum(m)<=3:
                c=np.zeros((36,3)); c[i,j]=1; c=(c+par*S(c))/2; c[abs(c)<1e-8]=0
                v=c.ravel()
                if not v.any(): continue
                A=np.vstack([seen,v])
                if np.linalg.matrix_rank((M[:400]@A.T.reshape(36,-1)).reshape(400*len(A) if False else -1,1) if False else np.array([(M[:400]@a.reshape(36,3)).ravel() for a in A]),tol=1e-7)==len(A):
                    seen=A; out.append(((i,j),c))
    return out
pw=[1,2,3]; T=[terms(-1),terms(1),terms(-1)]
def solve(active,C0,iters=700,tmax=45):
    Bs=[]
    for t in range(3):
        A=np.array([T[t][n][1].ravel() for n in active[t]])
        V=np.array([(M@a.reshape(36,3)).ravel() for a in A]).T/np.sqrt(len(P))
        U,s,Vt=np.linalg.svd(V,full_matrices=False); Bs.append((Vt/s[:,None])@A)
    off=np.cumsum([0]+[len(b) for b in Bs]); pre=np.concatenate([smooth(b) for b in Bs])
    x=np.concatenate([np.linalg.lstsq(np.array([(M@b.reshape(36,3)).ravel() for b in B]).T,(M@c).ravel(),rcond=None)[0] for B,c in zip(Bs,C0)])
    coeffs=lambda x:[(x[off[i]:off[i+1]]@Bs[i]).reshape(36,3) for i in range(3)]
    samples=np.unique(np.concatenate([[.03,.07,.12],np.linspace(0,1,41)[1:]]))
    def fun(x):
        C=coeffs(x); f=0; gs=[0,0,0]
        for s in samples:
            w,mj,g=W(C[0]*s+C[1]*s*s+C[2]*s**3,G,grad=True)
            if not np.isfinite(w) or mj<.012: return np.inf,x*0
            tgt=16-.03*min(1,(s/.15)**2); ex=max(0,w-tgt); dw=2*ex; f+=ex**2
            if s==1: e2=max(0,w-7.7); f+=10*e2**2; dw+=20*e2
            if dw:
                for i in range(3): gs[i]=gs[i]+dw*s**pw[i]*g
        return f,np.concatenate([B@g.ravel() if not np.isscalar(g) else np.zeros(len(B)) for B,g in zip(Bs,gs)])
    if not np.isfinite(fun(x)[0]): return False,C0
    x,f,it=lbfgs(fun,x,pre,iters,tmax=tmax)
    return f<1e-8,coeffs(x)
C=list(np.load("cubic_deg3.npz")["C"])
act=[list(range(len(t))) for t in T]; print("terms",[len(a) for a in act],flush=True)
t0=time.time(); ok,C=solve(act,C); print("base",ok,flush=True)
def size(t,C):
    A=np.array([(M@T[t][n][1]).ravel() for n in act[t]]).T; co=np.linalg.lstsq(A,(M@C[t]).ravel(),rcond=None)[0]; return np.abs(co)*np.linalg.norm(A,axis=0), co
tried=set()
while time.time()-t0<500:
    cand=[]
    for t in range(3):
        sz,_=size(t,C); cand+=[(v,t,n) for v,n in zip(sz,act[t]) if (t,n) not in tried and len(act[t])>1]
    if not cand: break
    cand.sort(); batch=cand[:3 if sum(map(len,act))>24 else 1]
    new=[[n for n in act[t] if not any(b[1]==t and b[2]==n for b in batch)] for t in range(3)]
    old=act; act=new
    ok,C2=solve(new,C,tmax=30)
    if ok: C=C2; np.savez("sparse.npz",C=np.array(C),powers=pw); json.dump(act,open("act.json","w")); print("removed",len(batch),"left",[len(a) for a in act],int(time.time()-t0),flush=True)
    else:
        act=old
        if len(batch)==1: tried.add((batch[0][1],batch[0][2]))
        else:
            b=batch[0]; new=[[n for n in act[t] if not (b[1]==t and b[2]==n)] for t in range(3)]; act=new; ok,C2=solve(new,C,tmax=30)
            if ok: C=C2; np.savez("sparse.npz",C=np.array(C),powers=pw); json.dump(act,open("act.json","w")); print("removed 1 left",[len(a) for a in act],flush=True)
            else: act=old; tried.add((b[1],b[2]))
names=["x","y","z"]
for t in range(3):
    _,co=size(t,C)
    for n,c in zip(act[t],co):
        (i,j),_c=T[t][n]; a,b,k=MON[i]; print(f"s^{pw[t]}  f{names[j]}: x^{a} y^{b} z^{k}  {c:.4f}")
