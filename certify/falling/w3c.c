/* Fully outward-rounded version of second/w2.c. Same geometry and same Taylor-model method, but EVERY number that is not an
   exact dyadic constant is an interval [lo,hi]: each polynomial coefficient is stored as (-lo, hi) and every operation is done
   in FE_UPWARD on both parts, so the true value stays inside after every single operation. There is no assumed rounding
   allowance anywhere (w2.c charged coefficient rounding through a counted constant CR; that constant is gone).
   Remainders are upper bounds computed upward. Trust: IEEE directed rounding in the CPU, and gcc -frounding-math. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <fenv.h>
#include <immintrin.h>
#ifndef N
#define N 10            /* total degree in the two surface variables */
#endif
#ifndef QL
#define QL 4            /* number of retained powers of s: 0..QL-1 */
#endif
#define NC ((N+1)*(N+2)/2)
typedef double V __attribute__((vector_size(8*QL)));
typedef double VU __attribute__((vector_size(8*QL),aligned(8)));
static const double TINY=1e-280;
static int off[N+2], degof[NC];
#define IX(i,j) (off[i]+(j))
static double fmx(double a,double b){return a>b?a:b;}

/* ---------- intervals (upward mode; lower bounds through negation, volatile vs. compiler) */
typedef struct{double lo,hi;} I;
static double __attribute__((noinline)) mulu(double a,double b){volatile double x=a,y=b;return x*y;}
static double __attribute__((noinline)) addu(double a,double b){volatile double x=a,y=b;return x+y;}
static double __attribute__((noinline)) divu(double a,double b){volatile double x=a,y=b;return x/y;}
static double muld(double a,double b){return -mulu(-a,b);}
static double addd(double a,double b){return -addu(-a,-b);}
static I Ip(double a){I r={a,a};return r;}
static I iadd(I a,I b){I r={addd(a.lo,b.lo),addu(a.hi,b.hi)};return r;}
static I ineg(I a){I r={-a.hi,-a.lo};return r;}
static I isub(I a,I b){return iadd(a,ineg(b));}
static I imul(I a,I b){I r;
  r.hi=fmx(fmx(mulu(a.lo,b.lo),mulu(a.lo,b.hi)),fmx(mulu(a.hi,b.lo),mulu(a.hi,b.hi)));
  r.lo=-fmx(fmx(mulu(-a.lo,b.lo),mulu(-a.lo,b.hi)),fmx(mulu(-a.hi,b.lo),mulu(-a.hi,b.hi)));return r;}
static I idivi(I a,double n){I r={-divu(-a.lo,n),divu(a.hi,n)};return r;} /* n>0 */
static double imag_(I a){return fmx(fabs(a.lo),fabs(a.hi));}
static double imid(I a){return a.lo==a.hi?a.lo:0.5*(a.lo+a.hi);}
static double irad(I a,double m){return fmx(addu(a.hi,-m),addu(m,-a.lo));}
static I iexp(double x){ /* |x|<=16 */
  I y=Ip(x/256),s=Ip(1),t=Ip(1);               /* exact scaling */
  for(int k=1;k<=12;k++){t=idivi(imul(t,y),k);s=iadd(s,t);}
  double e=mulu(2,imag_(t));                   /* |y|<=1/16: tail < |last term| */
  s=iadd(s,(I){-e,e}); for(int k=0;k<8;k++)s=imul(s,s); return s;}
static void icossin(double x,I*c,I*s){ /* |x|<=4 */
  I y=Ip(x/16),t=Ip(1),C=Ip(1),S=Ip(0);
  for(int k=1;k<=14;k++){t=idivi(imul(t,y),k);
    if(k&1)S=(k&2)?isub(S,t):iadd(S,t); else C=(k&2)?isub(C,t):iadd(C,t);}
  double e=mulu(2,imag_(t)); I E={-e,e}; C=iadd(C,E);S=iadd(S,E);
  for(int k=0;k<4;k++){I c2=isub(imul(C,C),imul(S,S)),s2=imul(Ip(2),imul(C,S));C=c2;S=s2;}
  *c=C;*s=S;}

/* ---------- Taylor models on [-1,1]^2 x {|s|<=1} */
typedef struct{ V l[NC],h[NC]; double nd[N+1],nk[QL],n,e1,e2; int sd; } TM; /* coefficient in [-l,h]; e1: surface trunc, e2: s-trunc */
static void norms(TM*r){ double d[N+1]={0},k[QL]={0},n=0;
  for(int a=0;a<NC;a++)for(int q=0;q<=r->sd;q++){double x=fmx(fabs(r->l[a][q]),fabs(r->h[a][q]));d[degof[a]]+=x;k[q]+=x;}
  for(int i=0;i<=N;i++){r->nd[i]=d[i];n+=d[i];} for(int q=0;q<QL;q++)r->nk[q]=k[q]; r->n=n;}
static double E(const TM*a){return a->e1+a->e2;}
static double B(const TM*a){return a->n+E(a);}
#define VM(a,b) ((V)_mm512_max_pd((__m512d)(a),(__m512d)(b)))
static V splat(double s){V v;for(int q=0;q<QL;q++)v[q]=s;return v;}
static void mul(TM*restrict r,const TM*a,const TM*b){
  if(a->sd>b->sd){const TM*t=a;a=b;b=t;}
  static V bl[QL][NC],bh[QL][NC];
  for(int k=0;k<=a->sd;k++)for(int x=0;x<NC;x++){V v={0},w={0};for(int q=0;q+k<QL;q++){v[q+k]=b->l[x][q];w[q+k]=b->h[x][q];}bl[k][x]=v;bh[k][x]=w;}
  V ol[NC],oh[NC]; memset(ol,0,sizeof ol);memset(oh,0,sizeof oh);
  for(int i=0;i<=N;i++)for(int j=0;i+j<=N;j++)for(int k=0;k<=a->sd;k++){
    double al=a->l[IX(i,j)][k],ah=a->h[IX(i,j)][k]; if(al==0&&ah==0)continue;
    /* a in [-al,ah], b in [-bl,bh]. three sign cases of a; each product rounded up, then the larger is added, rounded up */
    int m=N-i-j,c=al<=0?0:ah<=0?1:2; V p=splat(c==0?ah:c==1?al:ah),q=splat(c==0?-al:c==1?-ah:al);
    for(int i2=0;i2<=m;i2++){int o=IX(i+i2,j),z=IX(i2,0),l=m-i2;
      for(int j2=0;j2<=l;j2++){V BL=bl[k][z+j2],BH=bh[k][z+j2];
        if(c==0){oh[o+j2]+=VM(p*BH,q*BH);ol[o+j2]+=VM(p*BL,q*BL);}
        else if(c==1){oh[o+j2]+=VM(p*BL,q*BL);ol[o+j2]+=VM(p*BH,q*BH);}
        else{oh[o+j2]+=VM(p*BH,q*BL);ol[o+j2]+=VM(p*BL,q*BH);}}}}
  double t1=0,t2=0;
  { double sb=0; for(int d=0;d<=N;d++){ t1+=a->nd[d]*sb; sb+=b->nd[N-d]; } }     /* degree products beyond N */
  { double sb=0; for(int k=0;k<QL;k++){t2+=a->nk[k]*sb; sb+=b->nk[QL-1-k];} }
  double e1=a->e1*b->n+a->n*b->e1+E(a)*E(b)+t1+TINY;
  double e2=a->e2*b->n+a->n*b->e2+t2;
  memcpy(r->l,ol,sizeof ol);memcpy(r->h,oh,sizeof oh); r->sd=a->sd+b->sd<QL-1?a->sd+b->sd:QL-1; r->e1=e1;r->e2=e2; norms(r);}
/* r = x a + y b with x, y exact doubles */
static void lin(TM*r,double x,const TM*a,double y,const TM*b){
  double e1=fabs(x)*a->e1+fabs(y)*b->e1+TINY,e2=fabs(x)*a->e2+fabs(y)*b->e2,X=fabs(x),Y=fabs(y);
  int sd=a->sd>b->sd?a->sd:b->sd;
  for(int i=0;i<NC;i++){V l=X*(x<0?a->h[i]:a->l[i])+Y*(y<0?b->h[i]:b->l[i]),h=X*(x<0?a->l[i]:a->h[i])+Y*(y<0?b->l[i]:b->h[i]);r->l[i]=l;r->h[i]=h;}
  r->sd=sd;r->e1=e1;r->e2=e2;norms(r);}
static void con(TM*r,double x){memset(r,0,sizeof*r);r->l[0][0]=-x;r->h[0][0]=x;norms(r);}
static double c00(const TM*a){return .5*(a->h[0][0]-a->l[0][0]);}
/* replace by the exact polynomial of approximate midpoints. Only for the trial inverse p, which may be ANY polynomial: its quality is judged by the
   residual 1-a p (or 1-a p^2), which is then bounded with full intervals */
static void clr(TM*r){for(int i=0;i<NC;i++){V m=.5*(r->h[i]-r->l[i]);r->h[i]=m;r->l[i]=-m;}r->e1=r->e2=0;norms(r);}
/* r=1/a. returns 0 if not proven nonzero */
static int inv(TM*r,const TM*a){ TM p,t,one,q; con(&one,1);
  if(!(fabs(c00(a))>0))return 0; con(&p,1/c00(a));
  int deg=1; while(deg<N+(a->sd?QL:1)){mul(&t,a,&p);lin(&t,2,&one,-1,&t);mul(&q,&p,&t);p=q;clr(&p);deg*=2;}
  mul(&t,a,&p);lin(&t,1,&one,-1,&t); double R=B(&t); if(!(R<0.9))return 0;
  double om=-addu(R,-1);              /* lower bound of 1-R */
  double f=p.n/om; *r=p; r->e1=f*(t.n+t.e1); r->e2=f*t.e2; return 1;}
/* r=a^{-1/2}; success proves a>0 on the whole cell (1-a p^2=res, |res|<1), for real s */
static int isq(TM*r,const TM*a,double*res){ TM p,t,u,one; con(&one,1);
  if(!(c00(a)>0))return 0; con(&p,1/sqrt(c00(a)));
  int deg=1; while(deg<N+(a->sd?QL:1)){mul(&t,&p,&p);mul(&u,a,&t);lin(&u,1.5,&one,-0.5,&u);mul(&t,&p,&u);p=t;clr(&p);deg*=2;}
  mul(&t,&p,&p);mul(&u,a,&t);lin(&u,1,&one,-1,&u); double R=B(&u); *res=R; if(!(R<0.9)||!(c00(&p)>0))return 0;
  double om=-addu(R,-1), f=p.n/(2*om);  /* (1-R)^{-1/2}-1 <= R/(2(1-R)) */
  *r=p; r->e1=f*(u.n+u.e1); r->e2=f*u.e2; return 1;}

/* ---------- symbolic data: F = Re sum g[a][b] w^a conj(w)^b (a,b<=4), and trig-exp sums */
typedef struct{I re,im;} CI;
static CI cadd(CI a,CI b){CI r={iadd(a.re,b.re),iadd(a.im,b.im)};return r;}
static CI cmul(CI a,CI b){CI r={isub(imul(a.re,b.re),imul(a.im,b.im)),iadd(imul(a.re,b.im),imul(a.im,b.re))};return r;}
static CI cconj(CI a){CI r={a.re,ineg(a.im)};return r;}
static CI cr(double x,double y){CI r={Ip(x),Ip(y)};return r;}
typedef struct{CI g[5][5];} WP;
static void wpadd(WP*r,I s,const CI*p,const CI*q){ /* += s * p(w) conj(q(w)) */
  CI S={s,Ip(0)}; for(int a=0;a<5;a++)for(int b=0;b<5;b++)r->g[a][b]=cadd(r->g[a][b],cmul(S,cmul(p[a],cconj(q[b]))));}
/* functions: 0..2 Y, 3 C, 4..6 R at t0, 7..9 T*R', 10 S */
enum{NF=17};      /* 4+3p.. : coefficient of s^p of the polynomial part, p=0..3; 16: S (cubic version) */
static int CUB=0;
/* cylinder: F = sum e^{m rho}(A cos n th + Bs sin n th), m in -5..5, n in 0..5 */
typedef struct{int m,n;I A,Bs;} Term;
typedef struct{int cnt;Term t[66];} Tab;
static Tab cyl[NF][6];          /* derivatives: 0:1, 1:r, 2:th, 3:rr, 4:r th, 5:th th */
static const int DP[6]={0,1,0,2,1,0},DQ[6]={0,0,1,0,1,2};
typedef struct{I c[11][11];} UV; static UV cap[2][NF];
static int PSI=1;
typedef struct{int i,j,k;double c[3];} Mono; static Mono node[24][36];

static void settab(int f,I A[11][6],I Bb[11][6]){
  for(int d=0;d<6;d++){Tab*T=&cyl[f][d];T->cnt=0;
    for(int m=-5;m<=5;m++)for(int n=0;n<=5;n++){I a=A[m+5][n],b=Bb[m+5][n];
      double mp=1;for(int k=0;k<DP[d];k++)mp*=m; a=imul(a,Ip(mp));b=imul(b,Ip(mp));
      for(int k=0;k<DQ[d];k++){I a2=imul(Ip(n),b),b2=imul(Ip(-n),a);a=a2;b=b2;}
      if(a.lo==0&&a.hi==0&&b.lo==0&&b.hi==0)continue;
      Term*t=&T->t[T->cnt++];t->m=m;t->n=n;t->A=a;t->Bs=b;}}}
static void uvmul(UV*r,const UV*a,const UV*b){UV o;for(int i=0;i<11;i++)for(int j=0;j<11;j++)o.c[i][j]=Ip(0);
  for(int i=0;i<11;i++)for(int j=0;j<11;j++)if(a->c[i][j].lo!=0||a->c[i][j].hi!=0)
   for(int k=0;k<11;k++)for(int l=0;l<11;l++)if(b->c[k][l].lo!=0||b->c[k][l].hi!=0){
    if(i+k>10||j+l>10){fprintf(stderr,"uv overflow\n");exit(1);}
    o.c[i+k][j+l]=iadd(o.c[i+k][j+l],imul(a->c[i][j],b->c[k][l]));}
  *r=o;}
static UV uvz(void){UV r;for(int i=0;i<11;i++)for(int j=0;j<11;j++)r.c[i][j]=Ip(0);return r;}
static void uvacc(UV*r,I s,const UV*a){for(int i=0;i<11;i++)for(int j=0;j<11;j++)r->c[i][j]=iadd(r->c[i][j],imul(s,a->c[i][j]));}

static void buildPsi(void){
  I q3={sqrt(3.0),sqrt(3.0)}; q3.lo=nextafter(nextafter(q3.lo,0),0); q3.hi=nextafter(nextafter(q3.hi,9),9);
  if(!(mulu(q3.lo,q3.lo)<=3&&muld(q3.hi,q3.hi)>=3)){fprintf(stderr,"sqrt3\n");exit(1);}
  I t=imul(Ip(2),q3); CI Z=cr(0,0);
  for(int side=0;side<2;side++){ /* side 1: zeta=1/w, everything times zeta^4 */
    CI n[3][5]={{Z,cr(0,-1),Z,cr(0,1),Z},{Z,cr(1,0),Z,cr(1,0),Z},{cr(0,.5),Z,Z,Z,cr(0,.5)}};
    CI D[5]={cr(-1,0),Z,{t,Ip(0)},Z,cr(1,0)},Ds[5]={cr(-1,0),Z,{ineg(t),Ip(0)},Z,cr(1,0)};
    if(side){for(int c=0;c<3;c++)for(int a=0;a<2;a++){CI x=n[c][a];n[c][a]=n[c][4-a];n[c][4-a]=x;}
      CI x=D[0];D[0]=D[4];D[4]=x;x=Ds[0];Ds[0]=Ds[4];Ds[4]=x;}
    WP Y[4]; memset(Y,0,sizeof Y);
    if(PSI){for(int c=0;c<3;c++)wpadd(&Y[c],Ip(1),n[c],D); wpadd(&Y[2],Ip(.5),D,D);
    /* |Y|^2 = |D|^2 C with C below, because sum N_i^2 = -D D^* /4 , D^* = w^4-2 sqrt3 w^2-1 */
      for(int c=0;c<3;c++)wpadd(&Y[3],Ip(.5),n[c],n[c]);
      wpadd(&Y[3],Ip(-.125),Ds,D);wpadd(&Y[3],Ip(1),n[2],D);wpadd(&Y[3],Ip(.25),D,D);}
    else Y[3].g[0][0]=cr(1,0);
    for(int f=0;f<4;f++){
      if(!side){I A[11][6],Bb[11][6];for(int m=0;m<11;m++)for(int k=0;k<6;k++)A[m][k]=Bb[m][k]=Ip(0);
        for(int a=0;a<5;a++)for(int b=0;b<5;b++){CI g=Y[f].g[a][b];int nn=a-b,m=a+b-4+5; if(!PSI&&f==3&&!a&&!b)m=5;
          if(m<0||m>10)  { if(g.re.lo||g.re.hi||g.im.lo||g.im.hi)m=-1; else continue; }
          if(m<0){fprintf(stderr,"range %d\n",f);exit(1);} /* |a+b-4|<=4 always */
          int an=abs(nn); A[m][an]=iadd(A[m][an],g.re); Bb[m][an]=iadd(Bb[m][an],nn>=0?ineg(g.im):g.im);}
        settab(f,A,Bb);}
      UV s=uvz();
      for(int a=0;a<5;a++)for(int b=0;b<5;b++){ /* (u+iv)^a (u-iv)^b */
        CI p[11][11];for(int i=0;i<11;i++)for(int j=0;j<11;j++)p[i][j]=Z; p[0][0]=cr(1,0);
        for(int k=0;k<a+b;k++){CI o[11][11];for(int i=0;i<11;i++)for(int j=0;j<11;j++)o[i][j]=Z;
          CI iv=cr(0,k<a?1:-1);
          for(int i=0;i<10;i++)for(int j=0;j<10;j++){o[i+1][j]=cadd(o[i+1][j],p[i][j]);o[i][j+1]=cadd(o[i][j+1],cmul(iv,p[i][j]));}
          memcpy(p,o,sizeof p);}
        for(int i=0;i<11;i++)for(int j=0;j<11;j++)s.c[i][j]=iadd(s.c[i][j],cmul(p[i][j],Y[f].g[a][b]).re);}
      cap[side][f]=s;}
  }}
/* complex Laurent arrays for the trig-exp products (all entries dyadic, exact) */
typedef struct{double re[11][11],im[11][11];} LA; /* [m+5][n+5] */
static LA lamul(const LA*a,const LA*b){LA r;memset(&r,0,sizeof r);
  for(int i=0;i<11;i++)for(int j=0;j<11;j++)if(a->re[i][j]!=0||a->im[i][j]!=0)for(int k=0;k<11;k++)for(int l=0;l<11;l++)
   if(b->re[k][l]!=0||b->im[k][l]!=0){int m=i+k-5,n=j+l-5;if(m<0||m>10||n<0||n>10){fprintf(stderr,"la range\n");exit(1);}
    r.re[m][n]+=a->re[i][j]*b->re[k][l]-a->im[i][j]*b->im[k][l];r.im[m][n]+=a->re[i][j]*b->im[k][l]+a->im[i][j]*b->re[k][l];}
  return r;}
static void buildP(const Mono*ca,const Mono*cb,double t0,double T){
  LA cs,sn,mch,ch,one;memset(&cs,0,sizeof cs);sn=mch=ch=one=cs;one.re[5][5]=1;
  cs.re[5][6]=cs.re[5][4]=.5;sn.im[5][6]=-.5;sn.im[5][4]=.5;ch.re[6][5]=ch.re[4][5]=.5;mch.re[6][5]=-.5;mch.re[4][5]=.5;
  static I A[12][11][6],Bb[12][11][6];for(int f=0;f<12;f++)for(int m=0;m<11;m++)for(int k=0;k<6;k++)A[f][m][k]=Bb[f][m][k]=Ip(0);
  for(int s=0;s<2;s++)for(int f=4;f<16;f++)cap[s][f]=uvz();
  for(int a=0;a<36;a++){int i=ca[a].i,j=ca[a].j,k=ca[a].k; I c[12]; for(int q=0;q<12;q++)c[q]=Ip(0);
    if(CUB)for(int q=0;q<3;q++){I C1=Ip(node[0][a].c[q]),C2=Ip(node[1][a].c[q]),C3=Ip(node[2][a].c[q]),m=Ip(t0),h=Ip(T);
      c[q]=imul(m,iadd(C1,imul(m,iadd(C2,imul(m,C3)))));                                   /* C1 m + C2 m^2 + C3 m^3 */
      c[q+3]=imul(h,iadd(C1,imul(m,iadd(imul(Ip(2),C2),imul(Ip(3),imul(m,C3))))));          /* h (C1 + 2 C2 m + 3 C3 m^2) */
      c[q+6]=imul(imul(h,h),iadd(C2,imul(Ip(3),imul(m,C3)))); c[q+9]=imul(imul(h,imul(h,h)),C3);}
    else for(int q=0;q<3;q++){I d=isub(Ip(cb[a].c[q]),Ip(ca[a].c[q]));c[q]=iadd(Ip(ca[a].c[q]),imul(d,Ip(t0)));c[q+3]=imul(d,Ip(T));}
    LA l=one;for(int q=0;q<i;q++)l=lamul(&l,&cs);for(int q=0;q<j;q++)l=lamul(&l,&sn);for(int q=0;q<k;q++)l=lamul(&l,&mch);
    for(int q=0;q<5-i-j-k;q++)l=lamul(&l,&ch);
    for(int f=0;f<12;f++)for(int m=0;m<11;m++)for(int n=0;n<=5;n++){double w=n?2:1; /* real function: n and -n conjugate */
      if(l.re[m][5+n]!=l.re[m][5-n]||l.im[m][5+n]!=-l.im[m][5-n]){fprintf(stderr,"real?\n");exit(1);}
      A[f][m][n]=iadd(A[f][m][n],imul(c[f],Ip(w*l.re[m][5+n])));Bb[f][m][n]=iadd(Bb[f][m][n],imul(c[f],Ip(-w*l.im[m][5+n])));}
    for(int s=0;s<2;s++){double g=s?-1:1;UV X=uvz(),Y=uvz(),Zz=uvz(),S=uvz(),p=uvz();p.c[0][0]=Ip(1);
      X.c[1][0]=Ip(2);Y.c[0][1]=Ip(2*g);Zz.c[0][0]=Ip(g);Zz.c[2][0]=Zz.c[0][2]=Ip(-g);S.c[0][0]=S.c[2][0]=S.c[0][2]=Ip(1);
      for(int q=0;q<i;q++)uvmul(&p,&p,&X);for(int q=0;q<j;q++)uvmul(&p,&p,&Y);for(int q=0;q<k;q++)uvmul(&p,&p,&Zz);
      for(int q=0;q<5-i-j-k;q++)uvmul(&p,&p,&S);
      for(int f=0;f<12;f++)uvacc(&cap[s][4+f],c[f],&p);}}
  for(int f=0;f<12;f++)settab(4+f,A[f],Bb[f]);
  { LA l=one;for(int q=0;q<5;q++)l=lamul(&l,&ch);I AA[11][6],BB[11][6];
    for(int m=0;m<11;m++)for(int n=0;n<6;n++){AA[m][n]=Ip(n?0:l.re[m][5]);BB[m][n]=Ip(0);} settab(16,AA,BB);}
  for(int s=0;s<2;s++){UV S=uvz(),p=uvz();p.c[0][0]=S.c[0][0]=S.c[2][0]=S.c[0][2]=Ip(1);for(int q=0;q<5;q++)uvmul(&p,&p,&S);cap[s][16]=p;}
}
/* ---------- cell-wise Taylor models of the table functions */
typedef struct{int side;double r0,th0,h; I er[11][N+1];double erb[11]; I ct[6][N+1],st[6][N+1]; double tail[11];} Cell;
static void cellinit(Cell*C){ if(C->side>=0)return; double h=C->h;
  I ep=iexp(C->r0),em=iexp(-C->r0),pw[11];pw[5]=Ip(1);
  for(int m=1;m<=5;m++){pw[5+m]=imul(pw[4+m],ep);pw[5-m]=imul(pw[6-m],em);}
  for(int m=0;m<11;m++){I x=pw[m];C->erb[m]=imag_(x);
    for(int k=0;k<=N;k++){C->er[m][k]=x;x=idivi(imul(x,Ip((m-5)*h)),k+1);}}   /* (m-5)*h exact: h is a short dyadic number */
  I c,s,cn=Ip(1),sn=Ip(0);icossin(C->th0,&c,&s);
  for(int n=0;n<6;n++){I p=Ip(1);
    for(int l=0;l<=N;l++){ /* d^l cos(n th)/l! h^l */
      I ca,sa;switch(l&3){case 0:ca=cn;sa=sn;break;case 1:ca=ineg(sn);sa=cn;break;case 2:ca=ineg(cn);sa=ineg(sn);break;default:ca=sn;sa=ineg(cn);}
      C->ct[n][l]=imul(ca,p);C->st[n][l]=imul(sa,p);p=idivi(imul(p,Ip(n*h)),l+1);}
    I c2=isub(imul(cn,c),imul(sn,s)),s2=iadd(imul(sn,c),imul(cn,s));cn=c2;sn=s2;}
  for(int q=0;q<=10;q++){double x=q*h,t=1;for(int k=1;k<=N+1;k++)t=t*x/k; /* sum_{d>N} x^d/d! <= t/(1-x/(N+2)) */
    double den=-addu(x/(N+2),-1); if(!(den>0)){fprintf(stderr,"h\n");exit(1);} C->tail[q]=t/den;}}
static void put(TM*r,int i,int lane,I v){double*l=&((double*)&r->l[i])[lane],*h=&((double*)&r->h[i])[lane];*l=addu(*l,-v.lo);*h=addu(*h,v.hi);}
static void get(TM*r,const Cell*C,int f,int d,int lane){ /* adds derivative d of function f into power lane of s */
  double e=0;
  if(C->side<0){const Tab*T=&cyl[f][d];
    for(int q=0;q<T->cnt;q++){const Term*t=&T->t[q];int M=t->m+5,am=abs(t->m);double ab=imag_(t->A)+imag_(t->Bs);
      I cf[N+1];for(int l=0;l<=N;l++)cf[l]=iadd(imul(t->A,C->ct[t->n][l]),imul(t->Bs,C->st[t->n][l]));
      for(int k=0;k<=N;k++){I x=C->er[M][k];if(x.lo==0&&x.hi==0)break;for(int l=0;l<=N-k;l++)put(r,IX(k,l),lane,imul(x,cf[l]));}
      e+=C->erb[M]*2*C->tail[am+t->n]*ab;}
    e+=TINY;
  }else{const UV*u=&cap[C->side][f];int p=DP[d],q=DQ[d];
    for(int i=p;i<11;i++)for(int j=q;j<11;j++){I c=u->c[i][j];if(c.lo==0&&c.hi==0)continue;
      double fac=1;for(int k=0;k<p;k++)fac*=i-k;for(int k=0;k<q;k++)fac*=j-k;
      for(int k=0;k<i+j-p-q;k++)c=imul(c,Ip(C->h)); c=imul(c,Ip(fac));
      if(i+j-p-q<=N)put(r,IX(i-p,j-q),lane,c); else e+=imag_(c);}
    e+=TINY;}
  r->e1+=e; if(lane>r->sd)r->sd=lane;}
static void get1(TM*r,const Cell*C,int f,int d){memset(r,0,sizeof*r);get(r,C,f,d,0);norms(r);}
/* jets of num/den: out[comp][6] */
static int quot(TM out[3][6],const Cell*C,int num,int den,int hass){
  static TM dn[6],K,t,u,nu; for(int d=0;d<6;d++)get1(&dn[d],C,den,d);
  if(!inv(&K,&dn[0]))return 0;
  for(int c=0;c<3;c++){TM*o=out[c];
    for(int d=0;d<6;d++){memset(&nu,0,sizeof nu);get(&nu,C,num+c,d,0);if(hass)for(int p=1;p<=(CUB?3:1);p++)get(&nu,C,num+3*p+c,d,p);norms(&nu);
      #define SUBT(x,a,b) {mul(&t,&o[a],&dn[b]);lin(&nu,1,&nu,-(x),&t);}
      switch(d){case 1:SUBT(1,0,1)break;case 2:SUBT(1,0,2)break;
        case 3:SUBT(2,1,1)SUBT(1,0,3)break;case 4:SUBT(1,1,2)SUBT(1,2,1)SUBT(1,0,4)break;case 5:SUBT(2,2,2)SUBT(1,0,5)break;}
      mul(&o[d],&K,&nu);}}
  (void)u;return 1;}
static void dot(TM*r,TM*a,TM*b){static TM x,y;mul(&x,&a[0],&b[0]);mul(&y,&a[1],&b[1]);lin(&x,1,&x,1,&y);mul(&y,&a[2],&b[2]);lin(r,1,&x,1,&y);}
/* density H^2 dA in the cell coordinates; 0 = immersion not proven on this cell */
static double worstres;
static int density(TM*Q,const Cell*C){
  static TM p[3][6],r[3][6],f[6][3],n[3],EE,F,G,g,L,M,Nn,t,u,y,y2;
  if(!quot(p,C,0,3,0)||!quot(r,C,4,16,1))return 0;
  for(int c=0;c<3;c++)for(int d=1;d<6;d++)lin(&f[d][c],1,&p[c][d],1,&r[c][d]);
  TM*a=f[1],*b=f[2];
  for(int c=0;c<3;c++){int c1=(c+1)%3,c2=(c+2)%3;mul(&t,&a[c1],&b[c2]);mul(&u,&a[c2],&b[c1]);lin(&n[c],1,&t,-1,&u);}
  dot(&EE,a,a);dot(&F,a,b);dot(&G,b,b);dot(&g,n,n);
  double res=9; if(!isq(&y,&g,&res))return 0; if(res>worstres)worstres=res;
  dot(&L,f[3],n);dot(&M,f[4],n);dot(&Nn,f[5],n);
  mul(&t,&EE,&Nn);mul(&u,&F,&M);lin(&t,1,&t,-2,&u);mul(&u,&G,&L);lin(&t,1,&t,1,&u);
  mul(&y2,&y,&y);mul(&u,&t,&y2);mul(&t,&u,&u);mul(Q,&t,&y);
  for(int i=0;i<NC;i++){Q->l[i]*=.25;Q->h[i]*=.25;} Q->e1*=.25;Q->e2*=.25;norms(Q);return 1;}

/* ---------- adaptive integration */
typedef struct{I w[QL];double e1,e2,ov;long cells,calls;int fail,maxd;} Res;
static int HALV=5; static double TOL=1e-6; static int MAXD=9; static long MAXC=2000000;
#ifdef FINE  /* tighter over-cover: only for the start piece */
static const double H0=26353590.0/67108864;
#else
static const double H0=3217.0/8192;
#endif
            /* 8*H0 > pi, slightly over-covers [0,pi] */
#ifdef FINE
#define NR 22
#else
#define NR 16                                    /* rho in [-NR*H0, NR*H0] */
#endif
static const double PIL=0x1.921fb54442d18p+1, PIH=0x1.921fb54442d19p+1; /* < pi < */
static void rec(Res*R,Cell C,int dep,double wt){
  static TM Q; if(R->fail||++R->calls>MAXC){R->fail=1;return;}
  cellinit(&C); int ok=density(&Q,&C); double ar=4*C.h*C.h;
  if(!ok||!(Q.e1*ar*wt<=TOL)||!(Q.e2<1e6)){
    if(dep>=MAXD||C.side>=0){R->fail=1; printf("  REJECT cell side %d rho %.4f theta %.4f h %.2g: %s\n",C.side,C.r0,C.th0,C.h,ok?"tolerance":"immersion not proven");return;}
    for(int k=0;k<4;k++){Cell D=C;D.h=C.h/2;D.r0=C.r0+((k&1)?D.h:-D.h);D.th0=C.th0+((k&2)?D.h:-D.h);rec(R,D,dep+1,wt);}
    return;}
  R->cells++; if(dep>R->maxd)R->maxd=dep;
  I AR=imul(Ip(wt),imul(Ip(4),imul(Ip(C.h),Ip(C.h))));
  for(int q=0;q<QL;q++){I s=Ip(0); for(int i=0;i<=N;i+=2)for(int j=0;i+j<=N;j+=2){I x={-Q.l[IX(i,j)][q],Q.h[IX(i,j)][q]}; s=iadd(s,idivi(x,(i+1)*(j+1)));}
    R->w[q]=iadd(R->w[q],imul(s,AR));}
  R->e1+=Q.e1*ar*wt;R->e2+=Q.e2*ar*wt;
  /* ov: bound of the integral over the part covered twice (strip above theta=pi, polar squares) */
  if(C.side>=0)R->ov+=B(&Q)*ar; else if(C.th0+C.h>=8*H0)R->ov+=B(&Q)*(8*H0-PIL)*2*C.h*wt;}
static Res run(const Mono*a,const Mono*b,double t0,double T){
  buildP(a,b,t0,T); Res R;memset(&R,0,sizeof R);worstres=0;
  double eps=iexp(-NR*H0).hi;
  for(int s=0;s<2;s++){Cell C;memset(&C,0,sizeof C);C.side=s;C.h=eps;rec(&R,C,0,1);}
  for(int i=0;i<2*NR&&!R.fail;i++)for(int j=0;j<8&&!R.fail;j++){Cell C;memset(&C,0,sizeof C);C.side=-1;C.h=H0/2;C.r0=-NR*H0+(2*i+1)*C.h;C.th0=(2*j+1)*C.h;rec(&R,C,0,2);}
  return R;}
static double maxover(const Res*R){ /* upper bound over s in [-1,1] */
  double best=-INFINITY;for(int k=-64;k<64;k++){I s={k/64.,(k+1)/64.},v=Ip(0);for(int q=QL-1;q>=0;q--)v=iadd(imul(v,s),R->w[q]);best=fmx(best,v.hi);}
  return best+R->e1+R->e2;}
/* start piece: t in [0,frac*T], centre t0=0. E(s) analytic in |s|<1, |E|<=e => every coefficient <=e */
static void start(const Res*R,double T,double frac){
  /* here the double cover must be charged too: its Taylor coefficients have no sign */
  double e=R->e1+R->e2+R->ov; printf("start: double cover <= %.2e ; T=%g W0 in [%.8f,%.8f]pi W1(s) in [%.3e,%.3e] W2(s) in [%.5e,%.5e]\n",R->ov,T,
   -((e-R->w[0].lo)/PIL),(R->w[0].hi+e)/PIL,R->w[1].lo-e,R->w[1].hi+e,R->w[2].lo-e,R->w[2].hi+e);
  int ok=(R->w[0].lo-e)/PIH<=16&&(R->w[0].hi+e)/PIL>=16&&R->w[1].lo-e<=0&&R->w[1].hi+e>=0; if(!ok)puts("start: INCONSISTENT with W(0)=16pi, W'(0)=0");
  double x=frac,b=R->w[2].hi+e,p=x; for(int q=3;q<QL;q++){b+=(imag_(R->w[q])+e)*p;p=p*x;} double om=-addu(x,-1); b+=e*p/om;
  printf("start: (W(t)-16pi)/t^2 <= %.6e for 0<t<=%g : %s\n",b/(T*T),mulu(x,T),b<0&&ok?"CERTIFIED <16pi (uses W(0)=16pi, W'(0)=0)":"NOT certified");}
/* Sign of dW/ds. W(s) = sum_q w_q s^q + E(s) for |s|<1, E analytic with |E| <= e (this includes the twice-covered part, whose size is <= ov on the
   whole complex disc). Schwarz-Pick for E/e gives |E'(s)| <= e/(1-|s|^2). Returns an upper bound of dW/ds over real |s|<=x, x=1/2 exactly. */
static double maxslope(const Res*R,double*lo){
  double e=addu(addu(R->e1,R->e2),R->ov),best=-INFINITY,low=INFINITY; e=divu(mulu(e,4),3);
  for(int k=-64;k<64;k++){I s={k/128.,(k+1)/128.},v=Ip(0);for(int q=QL-1;q>=1;q--)v=iadd(imul(v,s),imul(Ip(q),R->w[q]));best=fmx(best,v.hi);low=-fmx(-low,-v.lo);}
  *lo=addd(low,-e); return addu(best,e);}
/* same at the start: w0=16pi and w1=0 exactly, so dW/ds = s*(2 w2 + 3 w3 s + ...); every Taylor coefficient of E is <= e. Upper bound of (dW/ds)/s for 0<s<=x */
static double startslope(const Res*R,double x){
  double e=addu(addu(R->e1,R->e2),R->ov),b=mulu(2,addu(R->w[2].hi,e)),p=x;
  for(int q=3;q<QL;q++){b=addu(b,mulu(mulu(q,addu(imag_(R->w[q]),e)),p));p=mulu(p,x);}
  /* tail sum_{q>=QL} q e x^(q-2), p = x^(QL-2): = e p (QL/(1-x) + x/(1-x)^2) */
  double om=addd(1,-x); return addu(b,mulu(mulu(e,p),addu(divu(QL,om),divu(x,muld(om,om)))));}
/* remainder test: coarse-cell model against a tiny cell at a random point; ratio must stay <= 1 */
static void selftest(int leg,int cnt){double worst=0;int used=0;srand(7);buildP(node[leg],node[leg+1],.5,.0625);static TM Q,q;
  while(used<cnt){double U[6];for(int i=0;i<6;i++)U[i]=rand()/(double)RAND_MAX*2-1;Cell C,D;memset(&C,0,sizeof C);C.side=-1;C.r0=3*U[0];C.th0=1.5+1.5*U[1];C.h=.03+.12*fabs(U[2]);
    D=C;D.h=1e-4;D.r0+=U[3]*(C.h-1e-3);D.th0+=U[4]*(C.h-1e-3);cellinit(&C);cellinit(&D);if(!density(&Q,&C)||!density(&q,&D))continue;
    double x=(D.r0-C.r0)/C.h,y=(D.th0-C.th0)/C.h,s=U[5],a=0,b=0,sp=1;
    for(int k=0;k<QL;k++,sp*=s){b+=sp*.5*(q.h[0][k]-q.l[0][k]);double px=1;for(int i=0;i<=N;i++,px*=x){double py=px;for(int j=0;i+j<=N;j++,py*=y)a+=sp*py*.5*(Q.h[IX(i,j)][k]-Q.l[IX(i,j)][k]);}}
    double z=fabs(a-b)/(E(&Q)+E(&q));worst=fmx(worst,z);used++;}
  printf("selftest leg %d: %d random points, worst |difference|/remainder bound = %.3e (must be <=1)\n",leg,used,worst);}
/* arithmetic test: random interval polynomials in, mul/lin results out, in hex, for exact checking by fuzz.py */
static double rnd(void){return ldexp(rand()/(double)RAND_MAX*2-1,rand()%40-20)+ldexp(rand()/(double)RAND_MAX,-30);}
static void dump(const char*n,const TM*a){printf("%s",n);for(int i=0;i<NC;i++)for(int q=0;q<QL;q++)printf(" %a %a",-a->l[i][q],a->h[i][q]);printf(" %a %a\n",a->e1,a->e2);}
static void fuzz(int cnt){static TM a,b,r;srand(11);for(int c=0;c<cnt;c++){memset(&a,0,sizeof a);memset(&b,0,sizeof b);a.sd=c%2;b.sd=1+c%3;TM*z[2]={&a,&b};
    for(int k=0;k<2;k++){for(int i=0;i<NC;i++)for(int q=0;q<=z[k]->sd;q++){double x=rnd(),w=rand()%3?0:fabs(rnd());z[k]->l[i][q]=-x;z[k]->h[i][q]=x+w;}norms(z[k]);}
    dump("a",&a);dump("b",&b);mul(&r,&a,&b);dump("mul",&r);lin(&r,1.5,&a,-.3,&b);dump("lin",&r);}}
int main(int ac,char**av){
  if(fesetround(FE_UPWARD))return 1; setvbuf(stdout,0,_IOLBF,0);
  {volatile double o=1,x=1e-30;if(!(o+x>1)||!(-o-x>=-1)||!(muld(1/3.,3)<=mulu(1/3.,3))){puts("rounding mode broken");return 1;}}
  for(int i=0,k=0;i<=N;i++){off[i]=k;for(int j=0;i+j<=N;j++)degof[k++]=i+j;}
  if(ac<5){puts("usage: w2 nodes leg num0 num1 den [tol psi maxd] ; pieces [k/den,(k+1)/den], or: w2 nodes leg start T frac");return 1;}
  FILE*f=fopen(av[1],"r");int nn;Mono m;int cnt[24]={0};
  while(fscanf(f,"%d %d %d %d %lf %lf %lf",&nn,&m.i,&m.j,&m.k,m.c,m.c+1,m.c+2)==7)node[nn][cnt[nn]++]=m;
  int o=!strcmp(av[3],"mono"); if(ac>6+o)TOL=atof(av[6+o]);if(ac>7+o)PSI=atoi(av[7+o]);if(ac>8+o)MAXD=atoi(av[8+o]);
  buildPsi(); if(getenv("HALVINGS"))HALV=atoi(getenv("HALVINGS")); CUB=getenv("CUBIC")!=0; int leg=atoi(av[2]);
  if(!strcmp(av[3],"fuzz")){if(ac>5)fesetround(!strcmp(av[5],"near")?FE_TONEAREST:FE_DOWNWARD);fuzz(atoi(av[4]));return 0;}
  if(!strcmp(av[3],"self")){selftest(leg,atoi(av[4]));return 0;}
  if(!strcmp(av[3],"mono")){ /* w3 nodes leg mono a b den tol : pieces [k/den,(k+1)/den], model centred there with twice the radius; failing pieces are halved up to 5 times */
    if(ac<7)return 1; int a=atoi(av[4]),b=atoi(av[5]);double den=atof(av[6]);int bad=0;double worst=-INFINITY,W=0;
    struct{double c,h;int d;}st[64];
    for(int k=a;k<b;k++){int n=1;st[0].c=(2*k+1)/(2*den);st[0].h=1/(2*den);st[0].d=0;
      while(n){n--;double t0=st[n].c,h=st[n].h;int d=st[n].d; Res R=run(node[leg],node[leg+1],t0,2*h); double lo=0,u=INFINITY; if(!R.fail)u=maxslope(&R,&lo);
        if(!(u<0)){ if(d<HALV){st[n].c=t0+h/2;st[n].h=h/2;st[n].d=d+1;n++;st[n].c=t0-h/2;st[n].h=h/2;st[n].d=d+1;n++;continue;}
          bad++;printf("leg %d t [%.8f,%.8f] slope NOT certified (dW/dt in [%.4f,%.4f]pi) fail %d\n",leg,t0-h,t0+h,lo/(2*h)/PIL,u/(2*h)/PIL,R.fail);continue;}
        double w=maxover(&R)/PIL,s=u/(2*h);s=mulu(s,1/PIH);if(s>worst)worst=s;W=fmx(W,w);
        printf("leg %d t [%.8f,%.8f] immersed, dW/dt in [%.4f,%.4f] pi, W <= %.6f pi  cells %ld e1 %.1e e2 %.1e ov %.1e\n",leg,t0-h,t0+h,lo/(2*h)/PIL,s,w,R.cells,R.e1,R.e2,R.ov);}}
    printf("leg %d pieces %d..%d of %g: %d failed, max dW/dt <= %.6f pi, %s\n",leg,a,b,den,bad,worst,bad?"INCOMPLETE":"DECREASING");return 0;}
  if(!strcmp(av[3],"start")){double T=atof(av[4]);Res R=run(node[leg],node[leg+1],0,T);
    printf("start cells %ld e1 %.2e e2 %.2e fail %d worst residual %.3f\n",R.cells,R.e1,R.e2,R.fail,worstres);if(!R.fail){start(&R,T,atof(av[5]));double u=startslope(&R,atof(av[5]));printf("start: (dW/dt)/t <= %.6e for 0<t<=%g : %s\n",u/(T*T),T*atof(av[5]),u<0?"DECREASING":"slope sign NOT certified");}return 0;}
  if(ac<6)return 1;
  int a=atoi(av[3]),b=atoi(av[4]);double den=atof(av[5]);double W=0;int bad=0; /* den: power of two */
  for(int k=a;k<b;k++){double t0,T; if(b==a+1&&den<0){t0=-a/den;T=0;} else{t0=(2*k+1)/(2*den);T=1/(2*den);}
    if(den<0){t0=k;T=0;}
    Res R=run(node[leg],node[leg+1],t0,T); if(R.fail){bad++;printf("leg %d t0 %.8f T %.8f FAIL cells %ld\n",leg,t0,T,R.cells);continue;}
    double u=maxover(&R)/PIL; W=fmx(W,u);
    printf("leg %d t [%.8f,%.8f] immersed, W <= %.6f pi  (centre [%.6f,%.6f]) cells %ld depth %d e1 %.1e e2 %.1e res %.2f\n",leg,t0-T,t0+T,u,-(R.e1+R.e2+R.ov-R.w[0].lo)/PIH,(R.w[0].hi+R.e1+R.e2)/PIL,R.cells,R.maxd,R.e1,R.e2,worstres);}
  printf("leg %d pieces %d..%d of %g: %d failed, max W <= %.6f pi, %s\n",leg,a,b,den,bad,W,bad?"INCOMPLETE":W<16?"CERTIFIED < 16pi":"not < 16pi");
}
