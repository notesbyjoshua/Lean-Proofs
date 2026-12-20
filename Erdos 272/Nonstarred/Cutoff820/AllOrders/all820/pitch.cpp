#include <algorithm>
#include <numeric>
#include <iostream>
using namespace std;
int C[1600][1600];
int main(){
 int z[]={0,2,8,11,14,19,21,27,34},t[]={14,17,22,25,28,33,35,42,50},K[]={120,100,140,140,150,160,150,150,140},best[9][1600]={};
 for(int i=1;i<=1599;i++)for(int j=1;j<=1599;j++)C[i][j]=C[i-1][j]+C[i][j-1]-C[i-1][j-1]+(gcd(i,j)==1);
 for(int h=3;h<=1599;h++)for(int a=0;a<=h;a++){
 int b=h-a;
 int base=C[a][a]/2+C[b][b]/2+C[a][b]-(a>=2)-(b>=2)-(a*b>0);
 for(int w=0;w<=b;w++){
 int F=(a+1)*(b+1-w);
 for(int i=0;i<=min(a,2);i++) F-=max(0,min(b,2-i)-w+1);
 int D=base-(w>=2?C[w-1][b]-C[w-1][w-1]-1:0);
 for(int j=0;j<9&&100*w>=z[j]*h;j++)best[j][h]=max(best[j][h],100*F-(100-t[j])*D);
 }}
 for(int j=0;j<9;j++){
 for(int h=3;h<=1599;h++)best[j][h]=max(best[j][h],best[j][h-1]);
 long long sum=0;
 for(int h=3;h<=1599;h++) {
 long long x=best[j][h]-best[j][h-1];
 sum+=(1000000*x+h-1)/h;
 }
 cout<<z[j]<<" "<<sum<<" <= "<<1000000*K[j]<<endl;
 if(sum>1000000*K[j])return 1;
 }}
