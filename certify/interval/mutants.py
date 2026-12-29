"""Plant one mistake at a time in w3.c and see which test notices."""
import subprocess,sys,os,re,json
from multiprocessing import Pool
src=open('w3.c').read(); os.makedirs('mut',exist_ok=True)
M=[('none',None,None),
('sqrt3 replaced by 1.732',"I q3={sqrt(3.0),sqrt(3.0)};","I q3={1.732,1.732};"),
('one coefficient of the halfway shape has the wrong sign',"cr(0,-1),Z,cr(0,1),Z},{Z","cr(0,1),Z,cr(0,1),Z},{Z"),
('factor 2 forgotten in the bending formula',"lin(&t,1,&t,-2,&u)","lin(&t,1,&t,-1,&u)"),
('truncation error left out of products',"+E(a)*E(b)+t1+TINY","+E(a)*E(b)+TINY"),
('one eighth of the surface never visited',"for(int j=0;j<8&&!R.fail;j++)","for(int j=0;j<7&&!R.fail;j++)"),
('only half of each stretch covered',"T=1/(2*den);}","T=1/(4*den);}"),
('smoothness test ignored',"*res=R; if(","if(R>.5)R=.5; *res=R; if("),
('low and high ends swapped in one multiplication case',"else if(c==1){oh[o+j2]+=VM(p*BL,q*BL);ol[o+j2]+=VM(p*BH,q*BH);}","else if(c==1){oh[o+j2]+=VM(p*BH,q*BH);ol[o+j2]+=VM(p*BL,q*BL);}"),
('rounding left at the usual nearest mode',"if(fesetround(FE_UPWARD))return 1;","if(fesetround(FE_TONEAREST))return 1;")]
def sh(*a):
    try: return subprocess.run(a,capture_output=True,text=True,timeout=90).stdout
    except subprocess.TimeoutExpired: return ''
J=json.load(open('sab/jobs.json')); get=lambda c,q:next(j for j in J if j[0]==c and j[1]==q)
def go(i):
    n,a,b=M[i]; s=src
    if a: assert s.count(a)==1,(n,s.count(a)); s=s.replace(a,b)
    f=f'mut/m{i}'; open(f+'.c','w').write(s); fl='-O3 -march=native -frounding-math -ffp-contract=off -DQL=8'.split(); subprocess.run(['gcc',*fl,'-DN=12','-o',f,f+'.c','-lm'],check=True); r={}
    ctr=lambda o:(lambda m:tuple(map(float,m.groups())) if m else None)(re.search(r'W <= ([\d.]+) pi  \(centre \[([-\d.]+),([\d.]+)\]',o))
    o=sh(f,'nodes.txt','0','start','0.25','0.75','1e-7'); r['start = 16pi']='CERTIFIED <16' in o and 'NOT' not in o
    c=ctr(sh(f,'t_sphere.txt','0','0','1','-1','1e-7','0')); r['sphere = 4pi']=bool(c) and c[1]<=4<=c[2]
    c=ctr(sh(f,'t_ell.txt','0','0','1','-1','1e-7','0')); r['ellipsoid']=bool(c) and c[1]-1e-5<=4.8885017<=c[2]+1e-5
    m=re.search(r'bound = ([\d.e+-]+|-?nan|inf)',sh(f,'nodes.txt','3','self','600')); r['error terms']=bool(m) and float(m[1])<=1
    j=get('B',3); c=ctr(sh(f,'sab/B3.txt','0',str(j[2]),str(j[2]+1),'16','1e-6')); r['steep path']=bool(c) and c[0]>=max(j[5])-2e-3
    j=get('A',1); c=ctr(sh(f,'sab/A1.txt','0',str(j[2]),str(j[2]+1),'16','1e-6','0')); r['hidden break']=c is None
    # accuracy limit switched off (1e300): now ONLY the immersion test can refuse a broken path
    r['hidden break, accuracy limit off']=all('immersion not proven' in (o:=sh(f,f'sab/A{q}.txt','0',str(get('A',q)[2]),str(get('A',q)[2]+1),'16','1e300','0' if q<8 else '1')) and 'immersed, W' not in o for q in (0,2,3,6,9))
    ff=f+'f'; subprocess.run(['gcc',*fl,'-DN=4','-o',ff,f+'.c','-lm'],check=True); q=subprocess.run([sys.executable,'fuzz.py',ff],capture_output=True,text=True).stdout; r['rounding']=' 0 outside' in q
    bad=[k for k,v in r.items() if not v]; return f"{'PASS all tests' if not bad else 'caught by: '+', '.join(bad)}  <- {n}"
if __name__=="__main__":
    with Pool(4) as p:
        for x in p.imap(go,[int(x) for x in sys.argv[1:]] or range(len(M))): print(x,flush=True)
