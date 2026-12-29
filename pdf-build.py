# usage: python3 pdf-build.py OUT.html ; then print OUT.html to PDF with headless Chrome
import numpy as np, base64, re, sys, os
D=os.path.dirname(os.path.abspath(__file__))+'/'
A=np.load(D+'taylor20-1.npz')['hist']; B=np.load(D+'taylor20+1.npz')['hist']
y=np.concatenate([A[::-1],[16.00001],B]); n=len(y)
X=lambda i:50+i*(640-60)/(n-1); Y=lambda w:190-(w-3)*(170/14)
pts=" ".join(f"{X(i):.1f},{Y(w):.1f}" for i,w in enumerate(y))
lines="".join(f'<line x1="50" x2="630" y1="{Y(w):.1f}" y2="{Y(w):.1f}" stroke="{c}" stroke-dasharray="5 4"/><text x="44" y="{Y(w)+4:.1f}" text-anchor="end">{t}</text>' for w,c,t in[(16,'#c2603a','16π'),(8,'#3f8a5b','8π'),(4,'#999','4π')])
graph=f'<svg viewBox="0 0 640 215" class="plain">{lines}<polyline points="{pts}" fill="none" stroke="#2f6fb0" stroke-width="2.2"/><text x="340" y="{Y(16)-7:.0f}" text-anchor="middle">halfway shape</text><text x="60" y="208">round, orange side out</text><text x="630" y="208" text-anchor="end">round, blue side out</text></svg>'
img=base64.b64encode(open(D+'strip.png','rb').read()).decode()
page=open(D+'floor-16pi.html').read()
svgs=re.findall(r'<svg.*?</svg>',page,flags=re.S)
V=dict(a='#2f6fb0',b='#c2603a',c='#3f8a5b',d='#8a55a8',fg='#1d1d1f')
svgs=[re.sub(r'var\(--(\w+)\)',lambda m:V[m.group(1)],s) for s in svgs]
html=open(D+'pdf-body.html').read().replace('{{S1}}',svgs[0]).replace('{{S2}}',svgs[1]).replace('{{GRAPH}}',graph).replace('{{IMG}}',img).replace('{{FLIP}}',base64.b64encode(open(D+'donut/flip.png','rb').read()).decode()).replace('{{DONUT}}',base64.b64encode(open(D+'donut/selfflip.png','rb').read()).decode()).replace('{{PEAK}}',f"{max(A.max(),B.max(),16.0027):.3f}")
open(sys.argv[1],'w').write(html)
