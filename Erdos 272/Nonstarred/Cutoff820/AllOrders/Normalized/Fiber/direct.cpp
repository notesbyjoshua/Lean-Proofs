#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>
#include <cassert>
#include <numeric>
using namespace std;
using I=long long;
I root(I x){ assert(x>=0); I a=sqrtl(x);while(a*a>x)--a;while((a+1)*(a+1)<=x)++a;return a;}
I tri(I a){return a>0?a*(a+1)/2:0;}
I S(I n,I k){return tri(n-k+1)-tri(n/2-k+1)-tri((n-1)/2-k+1);}
I cut(I n,I p,I w){I a=p-w*(n+1-w);return (2*w>=n+1||a<=0)?n:n-2*w-root(4*a-1);}
I L(I n,I m,I u,I p,I x0,I deficit){
 if(m<2*u+2)return 100000000000000LL;
 I k=m-u,total=0;
 for(I d=1;d*(k-1)<n;d++){
 I x=max(x0,(k-1)*d+1); I t=2;for(I q=2;q<=u+1;q++)if(d%q==0)t=max(t,2+u/(q-1));
 I T=(n+d-1)/d,b=min(d,n-(k-1)*d),c=(T-t+1)/(k-t+1),f=min(c,2+(t-2)/(k-t+1)),X=n,v=T;
 I l=max({m,t*d,n-(k-t)*d}),pl=p-S(n,m)+S(n,l);
 if(pl>0){
 I lo=l,hi=n;
 while(lo<hi){I mid=(lo+hi)/2;if(S(mid,l)>=pl)hi=mid;else lo=mid+1;}
 X=n-lo;v=X?min(T,(X+2*d-2)/d):0;}
 l=max(m,t*d);pl=p-S(n,m)+S(n,l);I w=(t-1)*d,rp=(k-t)*d+1;
 if(k>=2*t-1&&pl>0){
 I z0=cut(n,pl,w);
 if(4*pl<=(n+1-rp)*(n+1-rp)){
 I Q=pl-w*(n-rp-w);
 I j=Q<=0?0:(root(8*Q-1)-1)/2;
 z0=max(z0,Q<=0?n:n-j-w);}
 X=min(X,z0);}
 // Additional bounds at actual board size, using its missing interval budget
 I low=max({m,t*d,x-(k-t)*d});
 I need=S(x,low)-deficit;
 if(need>0){
   I a=low,b0=x;
   while(a<b0){I z=(a+b0)/2;if(S(z,low)>=need)b0=z;else a=z+1;}
   I E=x-a;
   X=min(X,E);v=min(v,E?(E+2*d-2)/d:0LL);
 }
 I need2=S(x,l)-deficit;
 if(k>=2*t-1 && 2*l<=x+1 && need2>0 && rp<=x){
   I z1=cut(x,need2,w);
   if(2*w>=x+1||need2<=w*(x+1-w))z1=n;
   if(4*need2<=(x+1-rp)*(x+1-rp)){
      I Q=need2-w*(n-rp-w);
      I j=Q<=0?0:(root(8*Q-1)-1)/2;
      z1=max(z1,Q<=0?n:n-j-w);
   }
   X=min(X,z1);
 }
 auto F=[&](I a,I lines,I r)->I{
   if(!a||!lines)return 0;
   I g=min(lines*c,(n-w)/(k-t+1)),W=f*a;
   I D=2*min((u-r)*W,(u-r)*a+(t-1)*g)+u*(g-1);
   I y=2*W-1+D;return min({D+c*a,lines*c*a,max(W,(y+root(y*y-4*W*(W-1)))/2)});
 };
 I z=min(X,v+u),Z=min(X,v),R=F(z,b,0);
 I add=min({c*b*X,f*X+R,max(R,min(c*X,f*X+F(z,1,0))+F(Z,b-1,1))});
 total+=add;
 }
 return total;
}
I fees[258][8],HH[2][8][14400];
void init(){
 for(int i=7;i<=162;i++)for(int j=1;j<=7;j++){cin>>fees[i][j];assert(fees[i][j]>0);}
 vector<int> pf[14400];int phi[14400];
 iota(phi,phi+14400,0);
 for(int p=2;p<14400;p++)if(pf[p].empty())for(int i=p;i<14400;i+=p){pf[i].push_back(p);phi[i]-=phi[i]/p;}
 for(I top:{839,998})for(int b=2;b<=top;b++) for(int g=b;g<=top;g+=b){
   int p=pf[b].front();
   I rho=find(pf[g].begin(),pf[g].end(),p)-pf[g].begin();
   I full=(pf[b].size()>=2 && (g/b)%p!=0);
   for(I q=2;q<=7;q++){
     I v=q*(rho-full)-phi[b];
     for(int t:pf[b])if(t!=pf[g].front())
       v+=min(2*q,(top-g)*(b/t)/g);
     HH[top==998][q][g]+=max(0LL,v);
   }
 }
}
I nonunit(I n,I k){I sum=0;for(I d=2;d*(k-1)<n;d++)sum+=S((n-1)/d+1,k);return sum;}

I Gsmall(I n,I r){
 I ma=0;
 for(I g=1;g<n;g++){
 I y=0;for(I t=1;t<=r-2;t++)if(g%t==0)y+=tri(r-t-1)-(t==1);
 ma=max(ma,y);}
 return nonunit(n,r)+ma;
}
#define DIRECT
#include "core.inc"
