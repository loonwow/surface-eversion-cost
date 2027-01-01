# builds the plain-language introduction PDF (run from this folder)
from reportlab.lib.pagesizes import letter
from reportlab.lib.units import inch
from reportlab.lib.styles import ParagraphStyle as S
from reportlab.lib.colors import HexColor, black
from reportlab.platypus import *
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.graphics.shapes import Drawing, PolyLine, Line, String
d='/usr/share/fonts/truetype/dejavu/'
for n,f in [('R','DejaVuSerif'),('B','DejaVuSerif-Bold')]: pdfmetrics.registerFont(TTFont(n,d+f+'.ttf'))
pdfmetrics.registerFontFamily('R',normal='R',bold='B',italic='R',boldItalic='B')
W=letter[0]-1.8*inch
p=S('p',fontName='R',fontSize=10,leading=13.8,spaceAfter=6)
h=S('h',parent=p,fontName='B',fontSize=11.5,spaceBefore=6,spaceAfter=4)
t=S('t',parent=h,fontSize=16.5,leading=21,spaceBefore=0)
c=S('c',parent=p,fontSize=8.3,leading=11,textColor=HexColor('#444444'))
s=[]
P=lambda x,st=p:s.append(Paragraph(x,st))
P('Turning a sphere inside out: what the paper is saying',t)
P('A plain-language introduction, to read before the full paper. 1 January 2027. <b>The paper is an unreviewed draft made by an AI system. No mathematician has checked it, so nothing here should be taken as proven.</b>',c)
P('The puzzle',h)
P('Imagine a ball made of a magic material. It can stretch and bend as much as you like, and it can pass straight through itself. The one thing it may never do is form a sharp crease or pinch. (Tearing and cutting are out too.) Can you turn it inside out?')
P('It sounds impossible, but the answer is yes. Stephen Smale proved it in the late 1950s, and people have since drawn and animated ways to do it.')
P('The question: how much bending does it take?',h)
P('Give every shape a score for how bent it is, called its <b>bending energy</b>. A round ball, of any size, scores the lowest possible: <b>4π</b> (about 12.57). Wrinkled and folded shapes score more.')
P('Every way of turning the ball inside out goes through complicated shapes, so the score rises and then comes back down. Think of hiking between two valleys: you care about the highest point of the trail. What is the lowest "mountain pass" that any route can have?')
P('The conjecture, which goes back to an idea of Robert Kusner from the early 1980s, is that the answer is <b>16π</b>: exactly four round balls\' worth of bending.')
P('What the paper claims',h)
P('<b>1. You cannot do it for less than 16π.</b> Mathematicians already showed that in every possible way of turning the ball inside out, there is some moment where four parts of the surface pass through the same point (Nelson Max and Thomas Banchoff; other proofs followed). A 1982 theorem of Peter Li and Shing-Tung Yau says a surface doing that must score at least 4 × 4π = 16π. So this half comes from known work.')
P('<b>2. You can do it with exactly 16π.</b> This is the part the paper adds, and it argues for it in two separate ways. The first is by hand, with no computer: it starts at a known halfway shape, closes off parts of the surface with pieces of round balls, and then closes three thin necks one by one. The second writes down one specific route, as a short formula, and has a computer show that it never creases and never scores above 16π. The rest of this page is about the second.')
P('What the formula\'s route looks like',h)
im='../paper/flip.png'
s.append(Image(im,width=W,height=W*1000/3500))
P('Left to right. Top: the whole surface. Bottom: the same surface cut open so you can see inside. Orange is the side that starts on the outside, blue the side that starts inside. At the end, blue is outside.',c)
P('The middle picture is the <b>halfway shape</b>. It is not new (Robert Bryant and Kusner studied this family of surfaces). It scores exactly 16π, has four parts meeting at one point, and is the highest point of the trail. From there the shape slides one way back to a round ball, and the other way back to a round ball that is inside out. The two halves are mirror images in effect (one is the other turned a quarter turn), so only one half needs checking.')
# energy curve
pts=[tuple(map(float,l.split())) for l in open('../paper/flip.dat') if l.strip() and l[0] in '-0123456789']
H=96; L=36; g=Drawing(W,H+18)
X=lambda x:L+(x+1)/2*(W-L-6); Y=lambda y:16+(y-3)/14.5*H
for v in (4,8,12,16):
    g.add(Line(L,Y(v),W-6,Y(v),strokeColor=HexColor('#bbbbbb' if v<16 else '#000000'),strokeWidth=.5,strokeDashArray=None if v<16 else [3,3]))
    g.add(String(L-5,Y(v)-3,f'{v}π',fontName='R',fontSize=8,textAnchor='end'))
g.add(PolyLine([k for x,y in pts for k in (X(x),Y(y))],strokeColor=HexColor('#1f4e99'),strokeWidth=1.6))
for x,l in [(-1,'round ball'),(0,'halfway'),(1,'inside out')]:
    g.add(String(X(x),2,l,fontName='R',fontSize=8,textAnchor={-1:'start',0:'middle',1:'end'}[x]))
s.append(KeepTogether([g,Paragraph('The score along the route. It starts at 4π, peaks at 16π halfway, and returns to 4π. It only rises and then only falls. This curve is from ordinary computer estimates; the guarantee is described below.',c)]))
P('How can anyone be sure about infinitely many shapes?',h)
P('The route contains infinitely many shapes, each with infinitely many points. Testing samples would not be enough, because something could go wrong between them. Instead, the computer chops the surface into small patches and the route into short time steps. For each piece it works out a <b>worst-case limit</b> that holds for everything inside it, using exact whole-number arithmetic. Then it adds up the limits. If even the worst case stays under 16π, the real value does too.')
P('Those calculations were checked by <b>Lean</b>, a program that verifies proofs one logical step at a time, and again by a second, separately written checker (nanoda).')
P('How much to trust it',h)
P('<b>Checked by Lean with nothing assumed:</b> the formula\'s route is crease-free, turns the ball inside out, and never scores above 16π: its score only falls on the way from the peak to either end. And no route can do better, because every route has a moment with four parts meeting at one point.')
P('<b>Only partly checked by Lean:</b> the argument by hand. Lean has checked some of its steps. Other sessions of the same AI tried to break it; no person has checked it.')
P('<b>Still needs a human:</b> someone has to confirm that the statements Lean was given really mean what this page says they mean. Lean checks logic, not whether the right question was asked. Both arguments and the programs all came from AI, and no mathematician has reviewed them.')
P('<b>Not new:</b> the question, the halfway shape, its score, the 16π minimum, and computer pictures of such a flip (John Sullivan and others). What would be new, if it holds up, is a <i>guarantee</i> that 16π is enough, rather than a numerical estimate. Three AI-run searches of the literature found no such guarantee in print, which does not show that there is none.')
P('<b>Not touched:</b> Kusner\'s original picture was that the halfway shape, left to itself, slides downhill to a round ball. Whether that slide always ends round is a separate open question. Neither route here is that slide, and the paper says nothing about it.')
P('Where to look in the full paper',h)
P('Section 1: the claim. Sections 3 to 10: the argument by hand. Section 11: why nothing can beat 16π. Section 12: limitations. Appendix A: the halfway shape, the formula, the computer check and what Lean checked.')
SimpleDocTemplate('Sphere inside out - plain-language introduction.pdf',pagesize=letter,leftMargin=.9*inch,rightMargin=.9*inch,topMargin=.55*inch,bottomMargin=.55*inch,title='Turning a sphere inside out: plain-language introduction').build(s)
