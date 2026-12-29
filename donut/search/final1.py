"""One side of the chosen halfway donut, strict grid. usage: final1.py side q0 M"""
import sys,pickle; from redo import *
sg,q0,M=(1 if int(sys.argv[1]) else -1),float(sys.argv[2]),int(sys.argv[3]); r=pickle.load(open('holdc500_2.pkl','rb'))[1]
c,fr,n1,st,g,f=slide1(r,sg,M=M,q0=q0,mu=.01,tl=float(sys.argv[4])); Ws=np.array([f.W(x) for x in fr])/np.pi
print(sg,q0,M,'halfway %.5f peak %.4f'%(Ws[0],Ws.max()),'after hold max %.3f'%Ws[n1-1:].max(),st,label(g,f,c),flush=True); pickle.dump((np.array(fr),Ws,n1),open(f'fin_{sg}_{q0}_{M}.pkl','wb'))
