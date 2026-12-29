import re,os
R='';E=R+'certify/exact/'
rd=lambda p:open(p,encoding='utf8').read().rstrip('\n')+'\n'
files=['SPEC.md','coeffs.txt','ref_numeric.py','src/tm.rs','src/main.rs','build.sh','jobs.txt','plan.txt','assemble.py','run.sh','tests/test_arith.py','tests/test_geometry.py','tests/test_extra.py','tests/test_perturbed.py']
head=rd(R+'for-friends/head.md')
o=[head]
o.append('\n# PART 2. The full argument (LaTeX source of the 15-page draft)\n\nPictures and data files named in it are not included; nothing depends on them.\nSections 4 and 5 also describe an older route and their programs, which are not in this file. For the main claim, the single falling path (4.2 and 4.3) and the straight line (4.4) are enough.\n\n~~~~latex\n'+rd(R+'paper/paper.tex')+'~~~~\n')
o.append('\n# PART 3. Why the program\'s "certified" implies the claim (METHOD.md)\n\n'+re.sub(r'^#',r'##',rd(E+'METHOD.md'),flags=re.M))
o.append('\n# PART 4. What the program printed when we ran it\n\n~~~~text\n'+rd(E+'out/result.txt')+'~~~~\n')
o.append('\n# PART 5. The program\n\nThe unpacking step in Part 1 writes each block below to a file with the name shown.\n')
for f in files:
    t=rd(E+f); assert '~~~~' not in t
    o.append(f'\n<!-- FILE {f} -->\n~~~~text\n{t}~~~~\n')
L=R+'certify/last-leg/'
o.append('\n## The same program for the straight line to a round sphere\n\nIts main.rs differs from the one above by four lines (search for "last leg").\n')
RUN='#!/bin/sh\n# needs the files of the main program one folder up; under a minute on 4 cores\nset -e; cd "$(dirname "$0")"; mkdir -p out; cp ../src/tm.rs src/; cp ../assemble.py ../build.sh .; rm -f out/main.txt; sh build.sh; ./cert coeffs.txt jobs.txt out/main.txt 5 6 14 4; python3 -I leg.py out/main.txt plan.txt | tee out/result.txt\n'
for f in ['src/main.rs','coeffs.txt','jobs.txt','plan.txt','leg.py','run.sh']:
    t=RUN if f=='run.sh' else rd(L+f); assert '~~~~' not in t
    o.append(f'\n<!-- FILE last-leg/{f} -->\n~~~~text\n{t}~~~~\n')
open('out.md','w',encoding='utf8').write(''.join(o))
