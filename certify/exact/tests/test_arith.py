import os; os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
"""Integer Taylor-model arithmetic (./cert arith) against exact rationals.
For every op: |exact result poly - returned poly| summed over ALL coefficients (also those above the degree cap)
+ the exact effect of input errors  <=  returned error.  For inverse: checks f*r=1 up to the claimed error at random points
with the input error at its extremes. isqrt guess: only that it is error-free and useful."""
import random,subprocess
from fractions import Fraction as Fr
random.seed(20261229)
ROW=[d*(d+1)//2 for d in range(17)]
def two(k): return Fr(2)**k
def rnd_model(kind,maxd=14):
    d=random.randint(0,maxd); nc=ROW[d+1]
    top={'ext':1<<55,'mid':1<<54,'small':1<<random.randint(0,20)}[kind if kind!='mix' else random.choice(['ext','mid','small'])]
    f=random.choice([lambda:random.choice([-top,top]),lambda:top,lambda:random.randint(-top,top),lambda:random.choice([0,0,0,random.randint(-top,top),-1,1])])
    c=[f() for _ in range(nc)]
    e=random.choice([0,1,random.randint(0,top),top,1<<55])
    return d,random.choice([0,random.randint(-80,120),random.randint(-5,60)]),e,c
def terms(m): 
    d,s,e,c=m; return {(q-j,j):Fr(c[ROW[q]+j])*two(-s) for q in range(d+1) for j in range(q+1) if c[ROW[q]+j]}
def parse(l):
    if l=='none': return None
    v=list(map(int,l.split())); assert len(v)==3+ROW[v[0]+1]; assert all(abs(x)<=1<<55 for x in v[3:]) and 0<=v[2]<=1<<55
    return v[0],v[1],v[2],v[3:]
def S(m): return sum(map(abs,terms(m).values()))
def ev(t,u,v): return sum(c*u**i*v**j for (i,j),c in t.items())
cases=[]
N=6000
for k in range(N):
    op=random.choice([0,0,0,0,1,1,2,2,3,6]); a=rnd_model(random.choice(['ext','mix','mid']),14 if op else random.choice([3,8,14])); b=rnd_model(random.choice(['ext','mix']),14 if op else random.choice([3,8,14])); n=random.randint(max(1,1),14)
    x=()
    if op==3: x=(random.choice([-1,1])*random.choice([0,1,3,random.randint(1,1<<40),1<<40]),random.randint(-40,40))
    if op==6: x=(random.choice([0,1,random.randint(0,1<<62)]),random.randint(-20,90))
    cases.append((op,n,a,b,x))
for k in range(1500):
    d=random.randint(0,10); nc=ROW[d+1]; c=[0]*nc; c[0]=random.choice([1,1,-1])*random.randint(1<<44,1<<55)
    for i in range(1,nc): c[i]=int(abs(c[0])*Fr(random.randint(-1000,1000),1000)*Fr(random.choice([1,3,9]),20)/(2+nc))
    cases.append((4 if random.random()<.8 else 5,random.randint(1,14),(d,random.randint(-60,120),random.choice([0,1,abs(c[0])>>random.randint(3,50)]),c),(0,0,0,[0]),()))
inp='\n'.join(' '.join(map(str,[op,n,a[0],b[0],a[1],a[2],*a[3],b[1],b[2],*b[3],*x])) for op,n,a,b,x in cases)+'\n'
out=subprocess.run(['./cert','arith'],input=inp,capture_output=True,text=True,check=True).stdout.split('\n')[:-1]
assert len(out)==len(cases)
cnt={};tight=[]
for (op,n,a,b,x),l in zip(cases,out):
    r=parse(l); cnt[(op,r is None)]=cnt.get((op,r is None),0)+1
    if r is None: assert op in(4,5); continue
    A,B,R=terms(a),terms(b),terms(r); ea,eb,er=a[2]*two(-a[1]),b[2]*two(-b[1]),r[2]*two(-r[1])
    if op in(0,1,2,3,6):
        E={}
        if op==0:
            for (i,j),c in A.items():
                for (p,q),f in B.items(): E[(i+p,j+q)]=E.get((i+p,j+q),0)+c*f
            ie=S(a)*eb+S(b)*ea+ea*eb
        elif op in(1,2):
            E=dict(A)
            for k,c in B.items(): E[k]=E.get(k,0)+(c if op==1 else -c)
            ie=ea+eb
        elif op==3: E={k:c*x[0]*two(-x[1]) for k,c in A.items()}; ie=ea*abs(x[0])*two(-x[1])
        else: E=A; ie=ea+x[0]*two(-x[1])
        diff=sum(abs(E.get(k,0)-R.get(k,0)) for k in set(E)|set(R))
        assert diff+ie<=er,(op,n,a,b,x,r)
        if er: tight.append(float((diff+ie)/er))
    elif op==4:
        for _ in range(4):
            u,v=[random.choice([Fr(-1),Fr(1),Fr(random.randint(-64,64),64)]) for _ in 'uv']
            for sg in(-1,1): 
                f=ev(A,u,v)+sg*ea; assert f!=0 and abs(1/f-ev(R,u,v))<=er
    else: assert r[2]==0
tight.sort(); print('ok',len(cases),'cases (op,none):count',cnt,'median tightness',tight[len(tight)//2])
