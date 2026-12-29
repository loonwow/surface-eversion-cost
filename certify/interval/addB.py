"""four of the first eight 'B' stretches turned out to stay under 16pi by the separate estimate, so the right answer there is 'under'. They are kept as
near-the-line honest cases, and eight more are drawn, accepted only when the separate estimate says the stretch goes over 16pi (decided before any checker saw them)."""
import json; from sabo import *
J=json.load(open('sab/jobs.json')); J=[j for j in J if not(j[0]=='B' and j[1]>=8)]; rng=np.random.default_rng(7); q=8; f=lambda c:E(c,h=.03,M=384,L=7.)
while q<16:
    S=smooth(rng,.5); k=int(rng.integers(0,16)); s=[f(N[1]+S*(k+x)/16) for x in (0,.5,1)]
    if max(s)<16.01: continue
    write(f'sab/B{q}.txt',N[1],N[1]+S); J.append(['B',q,k,16,None,[float(x) for x in s]]); q+=1; print(q-1,np.round(s,3),flush=True)
json.dump(J,open('sab/jobs2.json','w'))
