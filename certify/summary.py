"""Collect the certified pieces and check that they cover the whole path without gaps."""
import json,glob,os,sys,subprocess
if not __debug__: sys.exit("do not run with -O: the checks are asserts")
from fractions import Fraction as Fr
H=os.path.dirname(os.path.abspath(__file__))+"/out/"; s=json.load(open(H+"start.json")); assert s["bound"]<0
# start inputs: W(0) must be the multiple 16pi of 4pi and no other, and the slope enclosure must contain 0
pi=3.141592653589793; a0,e0=s["co"][0]; a1,e1=s["co"][1]; assert abs(a0/pi-16)+e0/pi<.01 and abs(a1)<=e1
# results must come from exactly this code and these shapes
os.chdir(os.path.dirname(H[:-1])); subprocess.run(["sha256sum","-c","--quiet","out/inputs.sha256"],check=True)
print(f"start: leg 0 from 0 to {s['tau']}: W/pi <= 16 {s['bound']:+.6f} (t/{s['tau']})^2"); legs={}
for f in glob.glob(H+"leg*.json"):
    for r in json.load(open(f)):
        if r: legs.setdefault(r["leg"],[]).append((r["seg"][0],r["seg"][1],r["upper"],r["MW"]/3.141592653589793,r["cells"]))
end=None
for k in range(4):
    x=sorted(legs.get(k,[])); pos=s["tau"] if k==0 else 0.; ok=bool(x) and x[0][0]<=pos
    for a,b,*_ in x: ok&=a<=pos+1e-12; pos=max(pos,b)            # ends are the same double j/n; coefficient slack in lin covers rounding
    ok&=pos>=1; print(f"leg {k}: {len(x)} pieces, covered {ok}, highest bound {max(t[2] for t in x) if x else None}, last piece bound {x[-1][2] if x else None}")
    end=x[-1][2] if x else None; assert ok and max(t[2] for t in x)<16
print("WHOLE PATH CERTIFIED: energy < 16pi after the start, final surface W/pi <=",end, "(< 8 needed)"); assert end<8
