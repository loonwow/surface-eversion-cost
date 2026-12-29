from cg2 import *
M=44; g=G(M,220); f=G(M,440,.01)
for th in (0,np.pi/2):
  for de,r1,r2 in((.03,.04,.15),(.02,.03,.13),(.015,.02,.12),(.02,.03,.2)):
    c=g.fit(surf(g,np.array((-3.77,.26,-.03)),de,th,r1,r2)); print(th,de,r1,r2,'%.3f %.3f'%(g.W(c)/np.pi,f.W(c)/np.pi),f.info(c)['minJ'])
