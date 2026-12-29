import re
s=open('verify.py').read().split("f1=G(M,300")[0]; exec(s.replace("n=360","n=360"))
def Wn(c,nn):
    global n,x,B,k; n=nn; x=2*np.pi*np.arange(n)/n+.0021; B=b1(M,x)[0]; k=np.fft.fftfreq(n,1/n); return W2(c)
f=G(M,300,.004); ff=G(M,900,.004); rows=[]
for i,c in enumerate(path[::2]): rows.append((abs(Wn(c,360)[0]-f.W(c)/np.pi),2*i))
rows.sort(reverse=True); print(rows[:5])
for _,i in rows[:4]: c=path[i]; print(i,'search formula 300/900: %.5f %.5f'%(f.W(c)/np.pi,ff.W(c)/np.pi),'second formula 360/600/900: %.5f %.5f %.5f'%tuple(Wn(c,q)[0] for q in(360,600,900)))
pk=np.argmax([f.W(c) for c in path]); print('peak frame',pk,ff.W(path[pk])/np.pi,Wn(path[pk],900)[0])
