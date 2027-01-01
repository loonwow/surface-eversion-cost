import sys
R=sys.argv[1] if len(sys.argv)>1 else '../'; K=R+'certify/exact/lean-kernel/'
rd=lambda p:open(p,encoding='utf8').read().rstrip('\n')+'\n'
def box(name,p,lang=''):
    t=rd(p); assert '~~~~' not in t; return f'\n## FILE {name}\n\n~~~~{lang}\n{t}~~~~\n'
o=[rd(R+'for-friends/head.md')]
o.append('\n# PART 2. The full text with both arguments (LaTeX source of the draft)\n\nPictures and data files named in it are not included; nothing depends on them.\n\n~~~~latex\n'+rd(R+'paper/paper.tex')+'~~~~\n')
o.append('\n# PART 3. The energy with ordinary numerics\n'+box('path.py',R+'simple-path/path.py','text'))
o.append('\n# PART 4. What Lean was asked, and what is trusted\n\nThe other Lean files hold the computation and the proof that it is right. They are in the zip.\n'
  +box('TRUST.md',K+'TRUST.md','text')+box('Spec.lean',K+'src/Spec.lean','text')+box('Result.lean',K+'src/Result.lean','text'))
open('out.md','w',encoding='utf8').write(''.join(o))
