#include <algorithm>
#include <numeric>
#include <iostream>
using namespace std;
int C[820][820];
int main(){
 static int best[51][51][820]={};
 for(int i=1;i<=819;i++)for(int j=1;j<=819;j++)C[i][j]=C[i-1][j]+C[i][j-1]-C[i-1][j-1]+(gcd(i,j)==1);
 for(int h=3;h<=287;h++)for(int a=0;a<=h;a++){
 int b=h-a;
 int base=C[a][a]/2+C[b][b]/2+C[a][b]-(a>=2)-(b>=2)-(a*b>0);
 for(int w=0;w<=b;w++){
 int F=(a+1)*(b+1-w);
 for(int i=0;i<=min(a,2);i++) F-=max(0,min(b,2-i)-w+1);
 int D=base-(w>=2?C[w-1][b]-C[w-1][w-1]-1:0);
 int z=min(50,100*w/h);
 for(int j=0;j<=50;j++)best[z][j][h]=max(best[z][j][h],100*F-(100-j)*D);
 }}
 for(int z=50;z>=0;--z)for(int j=0;j<=50;j++){
 for(int h=3;h<=287;h++){
 if(z<50)best[z][j][h]=max(best[z][j][h],best[z+1][j][h]);
 best[z][j][h]=max(best[z][j][h],best[z][j][h-1]);}
 for(int h=3;h<=287;h++)if(best[z][j][h]>best[z][j][h-1])
 cout<<z<<" "<<j<<" "<<h<<" "<<best[z][j][h]-best[z][j][h-1]<<"\n";
 }}
