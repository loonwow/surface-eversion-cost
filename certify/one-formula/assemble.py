#!/usr/bin/env python3
# Tools for the final step, onepath.py. Exact rationals only (int / Fraction; no float anywhere). See METHOD.md, part C.
from fractions import Fraction as Fr
D=1<<26; QI=1<<60; QB=1<<40
TEST=False  # set only by tests/
MAXK=60; NJ=32
def pi_bounds():
    # Machin: pi=16 atan(1/5)-4 atan(1/239); alternating series, consecutive partial sums enclose
    def at(n,m):
        s=Fr(0)
        for k in range(m): s+=Fr((-1)**k,(2*k+1)*n**(2*k+1))
        t=s+Fr((-1)**m,(2*m+1)*n**(2*m+1)); return min(s,t),max(s,t)
    a,b=at(5,30),at(239,12)
    return 16*a[0]-4*b[1],16*a[1]-4*b[0]
PLO,PHI=pi_bounds(); assert 3<PLO<PHI<Fr(22,7) and PHI-PLO<Fr(1,10**30)
def pmul(a,b):
    o=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): o[i+j]+=x*y
    return o
def shift_sup(p,x0,d):
    """(value at x0, sum_{j>=1}|coef|d^j) of the polynomial p re-expanded about x0"""
    p=list(p);n=len(p)
    for i in range(n):
        for j in range(n-2,i-1,-1): p[j]+=x0*p[j+1]
    r=Fr(0);dk=Fr(1)
    for c in p[1:]: dk*=d; r+=abs(c)*dk
    return p[0],r
def L(p,zero):  # the operator: p' or 2p+x p'. zero='even': p' again, but on [0,1]
    if zero and zero!='even': return [(2+k)*c for k,c in enumerate(p)]
    return [k*c for k,c in enumerate(p)][1:] or [Fr(0)]
class Rule:
    """interpolation at xi_i on [-1,1]; subintervals J=[x0-d,x0+d] of [-1,1] (or [0,1])"""
    def __init__(s,xi,zero):
        n=len(xi); assert len(set(xi))==n and n>=2 and all(abs(x)<=1 for x in xi)
        s.n=n;s.zero=zero;ell=[]
        for i in range(n):
            p=[Fr(1)]
            for j in range(n):
                if j!=i: p=pmul(p,[-xi[j]/(xi[i]-xi[j]),1/(xi[i]-xi[j])])
            ell.append(p)
        s.Lell=[L(p,zero) for p in ell]
        lo=0 if zero else -1; s.d=Fr(1-lo,2*NJ); s.J=[lo+s.d*(2*j+1) for j in range(NJ)]
        s.J=[Fr(x) for x in s.J]; assert s.J[0]-s.d==lo and s.J[-1]+s.d==1
        s.lam=[]     # s.lam[j][i] >= sup_J |L ell_i|
        for x0 in s.J: s.lam.append([up(abs(v)+r) for v,r in (shift_sup(q,x0,s.d) for q in s.Lell)])
        s.mon=[]     # s.mon[j][k] >= sup_J |L(x^k - I x^k)|, n<=k<=MAXK
        E=[]
        for k in range(n,MAXK+1):
            ip=[Fr(0)]*n
            for x,p in zip(xi,ell):
                xk=x**k
                for m in range(n): ip[m]+=xk*p[m]
            e=[-c for c in ip]+[Fr(0)]*(k+1-n); e[k]+=1; E.append([c for c in L(e,zero)])
        for x0 in s.J:
            s.mon.append([up(abs(v)+r) for v,r in (shift_sup(q,x0,s.d) for q in E)])
    def tail(s,j,q):
        """>= sum_{k>=n} q^k sup_J|L(x^k-I x^k)|;  for k>MAXK: |L x^k|<=k+2, |L I x^k|<=Lam"""
        assert 0<q<1
        t=sum(q**k*m for k,m in zip(range(s.n,MAXK+1),s.mon[j])); K=MAXK+1; La=sum(s.lam[j])
        return t+q**K*((La+2+K)/(1-q)+q/(1-q)**2)
def up(x):  # round a nonnegative rational up to a multiple of 2^-80 (keeps numbers short)
    return Fr(-((-x.numerator<<80)//x.denominator),1<<80) if x>=0 else 1/0
rules={}
def rule(xi,zero):
    k=(tuple(xi),zero)
    if k not in rules: rules[k]=Rule(xi,zero)
    return rules[k]
def check(c,h,r,B,nodes):
    """nodes: list of (s,lo,hi) Fractions. Returns an upper bound of W' on [c-h,c+h]"""
    assert h>0 and r>h and B>=0
    xi=[(s-c)/h for s,_,_ in nodes]; R=rule(xi,False); q=h/r
    v=[(lo,hi) for _,lo,hi in nodes]; sc=1/h
    m=[(a+b)/2 for a,b in v]; e=[(b-a)/2 for a,b in v]; assert all(x>=0 for x in e)
    p=[sum(mi*l[k] for mi,l in zip(m,R.Lell)) for k in range(len(R.Lell[0]))]
    worst=None
    for j,x0 in enumerate(R.J):
        a,b=shift_sup(p,x0,R.d)
        ub=sc*(a+b+sum(x*y for x,y in zip(e,R.lam[j]))+B*R.tail(j,q))
        worst=ub if worst is None else max(worst,ub)
    return worst
def dec(x,n=4): # upward-rounded decimal string of a rational, display only
    s=10**n; v=-((-x.numerator*s)//x.denominator); return ('-' if v<0 else '')+'%d.%0*d'%(abs(v)//s,n,abs(v)%s)
def parse(path):
    J={}
    for l in open(path):
        w=l.split()
        if not w or w[0]!='JOB': continue
        j={'c':Fr(int(w[3]),D),'r':Fr(int(w[5]),D),'raw':l.strip()}; assert w[2]=='c' and w[4]=='r'
        if 'TEST-SURFACE' in w and not TEST: raise SystemExit('refused: results of a test surface')
        if 'REFUSED' in w or w[-1]!='END': j['bad']=1; J[int(w[1])]=j; continue
        if 'DISC' in w: j['B']=Fr(int(w[w.index('DISC')+1]),QB)
        j['nodes']=[]
        if 'NODES' in w:
            i=w.index('NODES'); n=int(w[i+1]); t=list(map(int,w[i+2:i+2+3*n])); assert len(t)==3*n
            j['nodes']=[(Fr(t[3*k],D),Fr(t[3*k+1],QI),Fr(t[3*k+2],QI)) for k in range(n)]
            assert all(a<=b for _,a,b in j['nodes'])
        J[int(w[1])]=j
    return J
