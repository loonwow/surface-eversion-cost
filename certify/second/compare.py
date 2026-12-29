# consistency of our enclosures of W at piece centres with the other program's piece bounds; coverage check
import re,glob
o=[l for l in open('/mnt/project-files/eversion-paper/certify/out/full.log') if l.startswith('leg ') and 'W/pi' in l]
O=[(int(m[1]),float(m[2]),float(m[3]),float(m[4])) for m in (re.match(r'leg (\d) \[([\d.]+),([\d.]+)\] W/pi <= ([\d.]+)',l) for l in o)]
U=[]
for f in glob.glob('out/*.txt'):
    for l in open(f):
        m=re.match(r'leg (\d) t \[([\d.]+),([\d.]+)\] immersed, W <= ([\d.]+) pi  \(centre \[([\d.]+),([\d.]+)\]',l)
        if m: U.append((int(m[1]),)+tuple(map(float,m.groups()[1:])))
U.sort()
for g in range(4):
    p=[u for u in U if u[0]==g and u[2]>u[1]]; gap=any(a[2]!=b[1] for a,b in zip(p,p[1:])); q=[x for x in O if x[0]==g]
    n=bad=0; ex=[]
    for u in U:
        if u[0]!=g: continue
        c=(u[1]+u[2])/2
        for x in q:
            if x[1]<=c<=x[2]: n+=1; bad+= x[3]<u[4]; ex.append(x[3]-u[4])
    print(f"leg {g}: ours [{p[0][1]},{p[-1][2]}] gap={gap} max {max(u[3] for u in p):.6f}; other [{q[0][1]},{q[-1][2]}] {len(q)} pieces max {max(x[3] for x in q):.4f}; {n} centre comparisons, {bad} contradictions, other bound minus our lower value: {min(ex):.4f}..{max(ex):.4f}")
