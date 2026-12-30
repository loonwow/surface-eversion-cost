from fractions import Fraction as F
# numbers a+b*sqrt3 ; p1=(x,0,zeta), x^2=2/3, zeta=1/sqrt3 ; n1=p1
L=[list(map(int,l.split())) for l in open('/tmp/x/one/coeffs.txt')]
import math
a=F(0);b=F(0)
for k,i,j,l,*c in L:
    if k!=1 or j: continue
    for d,e in ((0,(i+1,l)),(2,(i,l+1))):
        if c[d]:
            i2,l2=e
            assert i2%2==0
            v=c[d]*F(2,3)**(i2//2)*F(1,3)**(l2//2)
            print('coef comp',d,'x^%d zeta^%d'%(i,l),c[d],'->',v,'/sqrt3' if l2%2 else '')
            if l2%2: b+=v
            else: a+=v
print(a,b,float((a+b/F(3**.5))/65536),1.5*float((a+b/F(3**.5))/65536))
print([l for l in L if l[0]==1])
