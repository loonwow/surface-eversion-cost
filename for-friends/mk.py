import re,os
R='';E=R+'certify/exact/';O=R+'certify/one-formula/'
rd=lambda p:open(p,encoding='utf8').read().rstrip('\n')+'\n'
files=['SPEC.md','coeffs.txt','check_numeric.py','src/tm.rs','src/main.rs','build.sh','jobs.txt','plan.txt','assemble.py','onepath.py','run.sh']
head=rd(R+'for-friends/head.md')
o=[head]
o.append('\n# PART 2. The full argument (LaTeX source of the draft)\n\nPictures and data files named in it are not included; nothing depends on them.\n\n~~~~latex\n'+rd(R+'paper/paper.tex')+'~~~~\n')
o.append('\n# PART 3. Why the program\'s "certified" implies the claim (METHOD.md)\n\n'+'This was written for an earlier path, a cubic with s from 0 to 1. For the present formula only these things change.\n\n'+re.sub(r'^#',r'##',rd(O+'README.md'),flags=re.M)+'\n'+re.sub(r'^#',r'##',rd(E+'METHOD.md'),flags=re.M))
o.append('\n# PART 4. What the program printed when we ran it\n\n~~~~text\n'+rd(O+'out/result.txt')+'~~~~\n')
o.append('\n# PART 5. The program\n\nThe unpacking step in Part 1 writes each block below to a file with the name shown.\n')
for f in files:
    t=rd(O+f); assert '~~~~' not in t
    o.append(f'\n<!-- FILE {f} -->\n~~~~text\n{t}~~~~\n')
open('out.md','w',encoding='utf8').write(''.join(o))
