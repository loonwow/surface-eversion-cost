import json,sys,collections
for f in sys.argv[1:]:
    R=[json.loads(l) for l in open(f)]; C=collections.defaultdict(list)
    ok=[r for r in R if r['start_gap']<.05 and r['nudge_normal_agree']>.5]
    print(f,len(R),'resolved starts',len(ok))
    for r in ok: C[(r['name'].split(':')[0], r['why'])].append(r)
    for k,v in sorted(C.items()):
        m=lambda q,fn=max: round(fn(r[q] for r in v),4)
        print(f"  {k[0]:11s} {k[1]:14s} n={len(v):3d} start {m('start',min)}..{m('start')} above-start {max(r['highest']-r['start'] for r in v):.4f} steprise {m('biggest_step_rise')} finegap {m('fine_gap')} ball10 {m('ball10')} ball25 {m('ball25')} maxH {m('maxH')} minJ {m('minJ',min)} agree {m('normal_agree',min)} end {m('end',min)}..{m('end')} sides +{sum(r['end_vol']>0 for r in v)}/-{sum(r['end_vol']<0 for r in v)}")
    for r in ok:
        if r['why']!='reached stop' or r['fine_gap']>.1 or r['highest']>r['start']+1e-3: print('   CHECK',r['name'],r['why'],{k:(round(r[k],4) if isinstance(r[k],float) else r[k]) for k in('start','highest','end','end_fine','fine_gap','ball10','minJ','stalls','iters')})
