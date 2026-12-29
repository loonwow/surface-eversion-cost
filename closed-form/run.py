import sys,time
exec(open("hp.py").read())
t=time.time(); b=compute(int(sys.argv[2])); print(time.time()-t,flush=True)
open("vals%s.txt"%sys.argv[2],"w").write("\n".join(map(str,[b[0]]+b[1])))
