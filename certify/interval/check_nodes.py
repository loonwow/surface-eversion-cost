"""nodes.txt = nodes.npz, monomial order, and half-turn parity (x and y parts: i+j odd; third part: i+j even), all exact."""
import numpy as np,os
H=os.path.dirname(os.path.abspath(__file__)); Z=np.load(H+'/../nodes.npz')['c']; M=[(i,j,k) for k in (0,1) for i in range(6) for j in range(6-i) if i+j+k<=5]
T=[l.split() for l in open(H+'/nodes.txt')]; assert len(T)==5*36
for a,w in enumerate(T):
    n,m=divmod(a,36); assert int(w[0])==n and tuple(map(int,w[1:4]))==M[m]; c=[float.fromhex(x) for x in w[4:]]; odd=(M[m][0]+M[m][1])%2
    assert all(c[q]==(Z[n][m][q] if ok else 0) for q,ok in enumerate((odd,odd,not odd))); assert n or not any(c)
print("OK: order, values, half-turn parity, node 0 is zero")
