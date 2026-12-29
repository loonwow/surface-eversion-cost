import os; H=os.path.dirname(os.path.abspath(__file__))
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
r=[l.split() for l in open(H+'/scan300.txt')]; W=np.load(H+'/../search/flip_path.npz')['W'][::2]
s=np.array([float(x[3]) for x in r])*100; u=np.array([float(x[4]) for x in r])*100
S=np.r_[s,-s[-2::-1]]; U=np.r_[u,u[-2::-1]]; E=np.r_[W,W[-2::-1]]; x=np.linspace(0,100,len(S))
plt.rcParams.update({'font.size':11,'axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':'#c3c2b7','text.color':'#0b0b0b','axes.labelcolor':'#52514e','xtick.color':'#52514e','ytick.color':'#52514e'})
fig,(a,b)=plt.subplots(2,1,figsize=(9,7),sharex=True,facecolor='#fcfcfb',height_ratios=[1,1.5])
for ax in (a,b): ax.set_facecolor('#fcfcfb'); ax.grid(axis='y',color='#e1e0d9',lw=.8); ax.axvline(50,color='#c3c2b7',lw=1,ls='--')
a.plot(x,E,color='#0b0b0b',lw=2); a.set_ylabel('bending energy (× π)'); a.set_ylim(0,19); a.set_title('Donut flip: energy, and the two volumes',loc='left',fontsize=13)
a.text(50,13.3,'middle: 12.1π',ha='center',fontsize=10,color='#52514e',bbox=dict(fc='#fcfcfb',ec='none')); a.text(x[90],17,'peak 16π',ha='center',fontsize=10); a.text(100-x[90],17,'peak 16π',ha='center',fontsize=10)
b.plot(x,U,color='#2a78d6',lw=2,label='sealed-off volume (every pocket counts as plus)'); b.plot(x,S,color='#eb6834',lw=2,label='signed volume (inside-out pockets count as minus)')
b.axhline(0,color='#898781',lw=1); b.set_ylabel('% of a round ball, same area'); b.set_ylim(-85,100); b.legend(frameon=False,loc='lower left',fontsize=10)
b.annotate(f'{u[-1]:.0f}%',(50,u[-1]),xytext=(50,u[-1]+12),ha='center',fontsize=10)
b.set_xlabel('position along the flip path (step number, not time)  0 = donut, 100 = inside-out donut')
fig.text(.01,.005,'Numerical estimate on our unreviewed path, not a proof. Second half is the first run backwards, so the mirror shape is built in.',fontsize=9,color='#52514e')
plt.tight_layout(rect=(0,.02,1,1)); import os; plt.savefig(H+'/donut-volumes.png',dpi=140)
