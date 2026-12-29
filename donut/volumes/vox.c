// stdin-less: vox mesh.bin nv nt n  ; mesh: double verts[nv][3], int tris[nt][3]. Marks voxels touched, labels complement components (6-conn), prints volumes, a deep point and winding number.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static double(*V)[3];static int(*T)[3];static int nv,nt,n,m;static double lo[3],h;static int*g;
static inline void mk(const double*p){int i=(p[0]-lo[0])/h+3,j=(p[1]-lo[1])/h+3,k=(p[2]-lo[2])/h+3;g[(i*(long)m+j)*m+k]=-1;}
static void tri(const double*a,const double*b,const double*c){
 double l=0;for(int q=0;q<3;q++){l=fmax(l,fabs(a[q]-b[q]));l=fmax(l,fabs(b[q]-c[q]));l=fmax(l,fabs(a[q]-c[q]));}
 int N=(int)(l/h*2.5)+1;for(int i=0;i<=N;i++)for(int j=0;i+j<=N;j++){double p[3];for(int q=0;q<3;q++)p[q]=a[q]+(b[q]-a[q])*i/N+(c[q]-a[q])*j/N;mk(p);}}
int main(int ac,char**av){nv=atoi(av[2]);nt=atoi(av[3]);n=atoi(av[4]);V=malloc(24L*nv);T=malloc(12L*nt);FILE*f=fopen(av[1],"rb");if(fread(V,24,nv,f)!=nv||fread(T,12,nt,f)!=nt)return 1;
 double hi[3];for(int q=0;q<3;q++){lo[q]=1e9;hi[q]=-1e9;for(int i=0;i<nv;i++){lo[q]=fmin(lo[q],V[i][q]);hi[q]=fmax(hi[q],V[i][q]);}}
 h=fmax(fmax(hi[0]-lo[0],hi[1]-lo[1]),hi[2]-lo[2])/n;m=n+7;long M=(long)m*m*m;g=calloc(M,4);
 for(int t=0;t<nt;t++)tri(V[T[t][0]],V[T[t][1]],V[T[t][2]]);
 long wall=0;for(long i=0;i<M;i++)wall+=g[i]<0;int*st=malloc(4*M);int lab=0;
 printf("wall %.5f\n",wall*h*h*h);
 for(long s0=0;s0<M;s0++)if(g[s0]==0){lab++;long c=0,sp=0;st[sp++]=s0;g[s0]=lab;long d[6]={1,-1,m,-m,(long)m*m,-(long)m*m};
  while(sp){long x=st[--sp];c++;int k=x%m,j=x/m%m,i=x/m/m;int ok[6]={k<m-1,k>0,j<m-1,j>0,i<m-1,i>0};for(int q=0;q<6;q++)if(ok[q]&&!g[x+d[q]]){g[x+d[q]]=lab;st[sp++]=x+d[q];}}
  if(c*h*h*h<1e-3&&lab>1)continue;
  // deep point: repeated try: random voxels of the component, largest free cube radius
  long best=-1;int br=-1;srand(1);for(int tr=0;tr<3000000&&lab>1&&(c>0);tr++){long x=((long)rand()*32768+rand())%M;if(g[x]!=lab)continue;int k=x%m,j=x/m%m,i=x/m/m,r=0;for(;;){r++;int bad=0;if(i<r||j<r||k<r||i+r>=m||j+r>=m||k+r>=m)break;for(int q=0;q<6;q++)if(g[x+r*d[q]]!=lab)bad=1;if(bad)break;}if(r>br){br=r;best=x;}}
  double w=0;if(lab>1&&best>=0){double p[3]={(best/m/m-3+.5)*h+lo[0],(best/m%m-3+.5)*h+lo[1],(best%m-3+.5)*h+lo[2]};
   for(int t=0;t<nt;t++){double a[3],b[3],e[3];for(int q=0;q<3;q++){a[q]=V[T[t][0]][q]-p[q];b[q]=V[T[t][1]][q]-p[q];e[q]=V[T[t][2]][q]-p[q];}
    double A=sqrt(a[0]*a[0]+a[1]*a[1]+a[2]*a[2]),B=sqrt(b[0]*b[0]+b[1]*b[1]+b[2]*b[2]),C=sqrt(e[0]*e[0]+e[1]*e[1]+e[2]*e[2]);
    double D=a[0]*(b[1]*e[2]-b[2]*e[1])-a[1]*(b[0]*e[2]-b[2]*e[0])+a[2]*(b[0]*e[1]-b[1]*e[0]);
    #define d3(x,y) (x[0]*y[0]+x[1]*y[1]+x[2]*y[2])
    w+=2*atan2(D,A*B*C+d3(a,b)*C+d3(b,e)*A+d3(a,e)*B);}w/=4*M_PI;
   printf("chamber vol %.5f winding %.2f depth %d at %.3f %.3f %.3f\n",c*h*h*h,w,br,p[0],p[1],p[2]);}}
 }
