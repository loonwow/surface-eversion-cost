"""Whole flip: ordinary donut e -> 16pi shape -> exact figure-8 donut O -> half turn (rigid) -> same way back = e with sides exchanged."""
import sys,pickle; from fast import *
sys.argv=['x','7']; import redo
from cls2 import classify
P,Wp,_=pickle.load(open('fin_1_0.01_28.pkl','rb')); N_,Wn,_=pickle.load(open('fin_-1_0.01_28.pkl','rb')); q=np.flatnonzero(Wn<9.5)
q=q[q>10][0]; pickle.dump((None,None,None,N_[:q+1],Wn[:q+1],5),open('fin_neg.pkl','wb')); print('neg side cut at',q,Wn[q],'pos end',Wp[-1])
