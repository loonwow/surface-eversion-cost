import json,re,glob
L=[(0,.1,16.0)]
for f in sorted(glob.glob('/tmp/w/certify/out/leg*.json')):
    for r in json.load(open(f)):
        if r: L.append((r['leg']+r['seg'][0],r['leg']+r['seg'][1],r['upper']))
L.sort(); o=lambda n,R:open(n,'w').write("x y\n"+"".join(f"{(a+b)/2:.5f} {u:.6f}\n" for a,b,u in R)); o('p1.dat',L[1:])
R=[]
for f in glob.glob('/tmp/w/interval/out/*.txt'):
    for l in open(f):
        m=re.match(r'leg (\d) t \[([\d.]+),([\d.]+)\] immersed, W <= ([\d.]+)',l)
        if m and m[2]!=m[3]: R.append((int(m[1])+float(m[2]),int(m[1])+float(m[3]),float(m[4])))
R.sort(); o('p3.dat',R); print(len(L)-1,len(R)); assert all(abs(a[1]-b[0])<1e-9 for a,b in zip(R,R[1:])),'gap'; print(R[0][0],R[-1][1])
