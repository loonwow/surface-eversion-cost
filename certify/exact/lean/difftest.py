# compares the Lean definitions (build/asm arith) with the Rust program (A/cert arith) on random models: exact equality of all integers
import random,subprocess,sys
R=random.Random(20261229); N=int(sys.argv[1]) if len(sys.argv)>1 else 40000
row=lambda d:d*(d+1)//2
def ri(b): 
    k=R.randint(0,b); return R.choice([-1,1])*R.randint(0,2**k)
def model(kind):
    d=R.choice([0,1,2,3,5,8,14]) if kind!='inv' else R.choice([0,1,2,4,6])
    b=R.choice([3,20,40,54,55]); s=R.choice([0,54,R.randint(-60,120),R.randint(-200,200)])
    c=[max(-2**55,min(2**55,ri(b))) for _ in range(row(d+1))]
    e=abs(ri(R.choice([0,10,55])))
    if R.random()<.04: c=[0]*len(c); e=R.choice([0,0,e])
    if kind=='inv':
        c0=R.choice([-1,1])*R.randint(2**30,2**54); c=[c0]+[int(ri(60)%max(1,abs(c0)//(R.choice([3*len(c),3*len(c),len(c)//2])+1)))*R.choice([-1,1]) for _ in c[1:]]; e=R.randint(0,max(1,abs(c0)>>R.randint(4,40)))
    return d,s,e,c
L=[];cnt={}
for _ in range(N):
    op=R.choice([0,0,1,2,3,4,4,6]); a=model('inv' if op==4 else ''); b=model(''); n=R.choice([1,3,6,14])
    x=y=0
    if op==3: x=ri(40); y=R.randint(-60,60)
    if op==6: x=abs(ri(62)); y=R.randint(-60,150)
    L.append(' '.join(map(str,[op,n,a[0],b[0],a[1],a[2],*a[3],b[1],b[2],*b[3],x,y]))); cnt[op]=cnt.get(op,0)+1
inp='\n'.join(L)+'\n'
r=[subprocess.run(c,input=inp,capture_output=True,text=True) for c in (['../cert','arith'],['build/asm','arith'])]
A,B=(x.stdout.splitlines() for x in r)
bad=[i for i,(p,q) in enumerate(zip(A,B)) if p!=q]
print('cases per op (0 mul,1 add,2 sub,3 scale,4 inverse,6 widen):',dict(sorted(cnt.items())),'lines',len(A),len(B),'"none":',A.count('none'),'different:',len(bad))
for i in bad[:3]: print(L[i][:200],'\n R',A[i][:200],'\n L',B[i][:200])
if r[0].stderr: print(r[0].stderr[:300])
sys.exit(bool(bad) or len(A)!=N or len(B)!=N)
