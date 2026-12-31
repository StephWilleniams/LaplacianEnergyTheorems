#include "simd.h"
#include "eigd.h"
int main(int c,char**v){double D=atof(v[1]);char b[64];while(fgets(b,64,stdin)){u32 a[32]={0};int n=parse6(b,a);if(LEd(a,n)-2*(n-alphaR(a,(1u<<n)-1))<D)fputs(b,stdout);}}
