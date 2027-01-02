// brute DEL < g6 : prints graphs with LE < 2tau+DEL, own cyclic Jacobi in long double
#include "core.h"
typedef long double L;
int main(int c,char**v){double DEL=atof(v[1]);char b[64];while(fgets(b,64,stdin)){u32 N[32];int n=rd6(b,N);L a[16][16],av=0;for(int i=0;i<n;i++)av+=__builtin_popcount(N[i]);av/=n;
 double T=2.0*(n-indep(N,(1u<<n)-1))+DEL;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)a[i][j]=i==j?__builtin_popcount(N[i])-av:-(L)(N[i]>>j&1);
 // cheap test: sum|diag| >= T already proves LE>=T
 for(int s=0;s<40;s++){L off=0,d=0;for(int i=0;i<n;i++){d+=fabsl(a[i][i]);for(int j=0;j<i;j++)off+=a[i][j]*a[i][j];}if(d>=T+1e-9)goto no;if(off<1e-34)break;
  for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){L g=a[p][q];if(fabsl(g)<1e-30)continue;L h=(a[q][q]-a[p][p])/(2*g),t=(h>=0?1:-1)/(fabsl(h)+sqrtl(h*h+1)),co=1/sqrtl(t*t+1),si=t*co;
   for(int k=0;k<n;k++){L x=a[k][p],y=a[k][q];a[k][p]=co*x-si*y;a[k][q]=si*x+co*y;}for(int k=0;k<n;k++){L x=a[p][k],y=a[q][k];a[p][k]=co*x-si*y;a[q][k]=si*x+co*y;}}}
 {L d=0;for(int i=0;i<n;i++)d+=fabsl(a[i][i]);b[strcspn(b,"\n")]=0;printf("%s %.12Lf\n",b,d-(T-DEL));}
 no:;}}
