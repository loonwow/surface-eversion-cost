import sys
R=sys.argv[1] if len(sys.argv)>1 else '../'; K=R+'certify/exact/lean-kernel/'
rd=lambda p:open(p,encoding='utf8').read().rstrip('\n')+'\n'
def box(name,p,lang=''):
    t=rd(p); assert '~~~~' not in t; return f'\n## FILE {name}\n\n~~~~{lang}\n{t}~~~~\n'
def part():
    h=rd(K+'src/Halfway.lean'); g=rd(K+'src/Geometry.lean'); c=lambda t,a,b:t[t.index(a):t.index(b,t.index(a))]
    q=g[g.index('def conj'):].split('\n'); n=next(i for i,l in enumerate(q) if l.startswith('def quart')); n+=1
    while q[n].startswith(' '): n+=1
    return '\n## The other definitions that the final theorem uses (from Halfway.lean and Geometry.lean)\n\n~~~~text\n'+c(h,'/-- a real function with its first','theorem Low.list')+'\n'.join(q[:n])+'\n~~~~\n'
o=[rd(R+'for-friends/head.md')]
o.append('\n# PART 2. The full argument (LaTeX source of the draft)\n\nPictures and data files named in it are not included; nothing depends on them.\n\n~~~~latex\n'+rd(R+'paper/paper.tex')+'~~~~\n')
o.append('\n# PART 3. The energy with ordinary numerics\n'+box('path.py',R+'simple-path/path.py','text'))
o.append('\n# PART 4. What Lean was asked, and what it takes as given\n\nThe other Lean files hold the computation and the proof that it is right. They are in the zip.\n'
  +box('TRUST.md',K+'TRUST.md','text')+box('Spec.lean',K+'src/Spec.lean','text')+box('Result.lean',K+'src/Result.lean','text')+part())
open('out.md','w',encoding='utf8').write(''.join(o))
