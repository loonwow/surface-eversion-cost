import json,sys
exec(open('common.py').read())
d=json.load(open('curves.json')); G=geom.FloatGrid(64)
wp=[l.split() for l in open('/mnt/project-files/sphere-shapes/whole-path.txt') if l[0]!='#']
orig=[(float(r[3]),float(r[1])) for r in wp]
legs=[(100*v,e) for v,e in zip(d['legs']['V'],d['legs']['E'])]
P,F=mesh(7);S=psi(P);M=mono(P)
u=np.array([np.cos(np.radians(75)),np.sin(np.radians(75)),0]); P6,F6=mesh(6);S6=psi(P6); r=(S6@u)[np.linalg.norm(S6-np.outer(S6@u,u),axis=1)<0.05].max()
p0=(r+1)*u; d0=-p0/(p0@p0); s0=0.6; ss=np.linspace(-s0,s0,121)
mid=[(100*vol(mob(S+M@cub(s),(1-(s/s0)**2)**2*d0),F)[0],float(G.W(cub(s))[0])) for s in ss]
edge=lambda s:100*vol(S+M@cub(s),F)[0]
bent=[p for p in orig if p[0]<edge(-s0)]+mid+[p for p in orig if p[0]>edge(s0)]
sc=np.linspace(0,1,161); ce=[float(G.W(cub(s))[0]) for s in sc]
left=[(-x,e) for x,e in zip(d['cubic']['D'],ce)][::-1]; right=list(zip(d['legs']['D'],d['legs']['E']))
json.dump(dict(orig=orig,legs=legs,bent=bent,b2=d['b2'],left=left,right=right,p0=p0.tolist()),open('plot.json','w'))
W,H=1600,1120; o=[]
T='#191919';T2='#666666';GR='#e6e6e6';BL='#257de0';OR='#f47230';AQ='#00b894'
def text(x,y,s,sz=22,c=T,a='start',b=400): o.append(f'<text x="{x}" y="{y}" font-size="{sz}" fill="{c}" text-anchor="{a}" font-weight="{b}">{s}</text>')
def line(pts,X,Y,c,w=3,dash=''):
    o.append(f'<polyline fill="none" stroke="{c}" stroke-width="{w}" stroke-linejoin="round" stroke-linecap="round" stroke-dasharray="{dash}" points="'+' '.join(f'{X(a):.1f},{Y(b):.1f}' for a,b in pts)+'"/>')
def axes(x0,x1,y0,y1,xt,X,Y,yt):
    for v in yt:
        o.append(f'<line x1="{x0}" x2="{x1}" y1="{Y(v)}" y2="{Y(v)}" stroke="{GR}"/>'); text(x0-12,Y(v)+7,f'{v}π',20,T2,'end')
    for v,l in xt: text(X(v),y1+30,l,20,T2,'middle')
x0,x1=100,1560
text(40,44,'The 16π peak does not have to sit at zero signed volume',30,b=600)
text(40,76,'Bending energy against signed volume (−100% and +100% are the round sphere with either side out)',21,T2)
def key(x,y,c,s,dash=''):
    o.append(f'<line x1="{x}" x2="{x+44}" y1="{y}" y2="{y}" stroke="{c}" stroke-width="5" stroke-dasharray="{dash}"/>'); text(x+56,y+7,s,21)
key(40,112,BL,'even flip (before)'); key(330,112,OR,'right half swapped for the older path'); key(800,112,AQ,'same flip, bent in space, peak moved right')
X=lambda v:x0+(v+100)/200*(x1-x0); Y=lambda e:640-(e-4)/(17-4)*(640-150)
axes(x0,x1,150,640,[(v,f'{v:+d}%' if v else '0') for v in (-100,-75,-50,-25,0,25,50,75,100)],X,Y,[4,8,12,16])
line(orig,X,Y,BL,4); line(legs,X,Y,OR,4); line(bent,X,Y,AQ,4)
def dot(x,y,c): o.append(f'<circle cx="{x}" cy="{y}" r="8" fill="{c}" stroke="#fff" stroke-width="3"/>')
i=60; dot(X(0),Y(16),BL); dot(X(mid[i][0]),Y(16),AQ); text(X(mid[i][0]),Y(16)-18,f'peak at {mid[i][0]:+.0f}%',21,a='middle')
text(X(0),Y(16)-18,'peak at 0',21,a='middle')
v2=100*d['b2']['V'][40]; o.append(f'<circle cx="{X(v2)}" cy="{Y(16)}" r="8" fill="#fff" stroke="{AQ}" stroke-width="3"/>'); text(X(v2)-20,Y(16)-18,f'other centre: {v2:+.0f}%',21,a='middle')
dot(X(legs[-1][0]),Y(legs[-1][1]),OR); text(X(legs[-1][0])-16,Y(legs[-1][1])+28,'computed to here',19,T2,'end')
text((x0+x1)/2,710,'signed volume',21,T2,'middle')
text(40,780,'Energy against distance moved from the halfway shape (joined flip)',24,b=600)
m=0.8; X2=lambda v:x0+(v+m)/(2*m)*(x1-x0); Y2=lambda e:1040-(e-7)/(17-7)*(1040-810)
axes(x0,x1,810,1040,[(v,f'{abs(v):.1f}') for v in (-0.8,-0.6,-0.4,-0.2,0,0.2,0.4,0.6,0.8)],X2,Y2,[8,12,16])
line(left,X2,Y2,BL,4); line(right,X2,Y2,OR,4); dot(X2(0),Y2(16),T)
text(X2(-0.42),Y2(15.2),'smooth half',21,a='middle'); text(X2(0.42),Y2(15.2),'older four-leg half',21,a='middle')
text((x0+x1)/2,1100,'distance moved (surface scaled to a fixed area)',21,T2,'middle')
open('g.html','w').write(f'<!DOCTYPE html><meta charset="utf-8"><body style="margin:0;background:#fff"><svg width="{W}" height="{H}" viewBox="0 0 {W} {H}" font-family="Arial,sans-serif">'+''.join(o)+'</svg>')
print(mid[i], edge(-s0),edge(s0))
