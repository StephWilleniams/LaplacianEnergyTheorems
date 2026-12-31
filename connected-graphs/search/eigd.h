// double precision Jacobi eigenvalues (reference)
#pragma once
#include <cmath>
static void eigJ(double*a,int n,double*d){for(int s=0;s<50;s++){double off=0;for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)off+=a[p*n+q]*a[p*n+q];if(off<1e-26)break;
 for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){double g=a[p*n+q];if(g==0)continue;double th=(a[q*n+q]-a[p*n+p])/(2*g),t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),s2=t*c;
  for(int k=0;k<n;k++){double x=a[k*n+p],y=a[k*n+q];a[k*n+p]=c*x-s2*y;a[k*n+q]=s2*x+c*y;}
  for(int k=0;k<n;k++){double x=a[p*n+k],y=a[q*n+k];a[p*n+k]=c*x-s2*y;a[q*n+k]=s2*x+c*y;}}}
 for(int i=0;i<n;i++)d[i]=a[i*n+i];}
template<class A> static double LEd(const A*adj,int n,int*mm=0){double a[1024],d[32];int m=0;for(int i=0;i<n;i++){int g=__builtin_popcount(adj[i]);m+=g;for(int j=0;j<n;j++)a[i*n+j]=i==j?g:-(double)(adj[i]>>j&1);}
 eigJ(a,n,d);double av=(double)m/n,s=0;for(int i=0;i<n;i++)s+=fabs(d[i]-av);if(mm)*mm=m/2;return s;}
