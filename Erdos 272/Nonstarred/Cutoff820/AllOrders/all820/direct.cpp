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
I L(I n,I m,I u,I p){
 if(m<2*u+2)return n*n*n;
 I k=m-u,total=0;
 for(I d=1;d*(k-1)<n;d++){
 I t=2;for(I q=2;q<=u+1;q++)if(d%q==0)t=max(t,2+u/(q-1));
 I T=(n+d-1)/d,b=min(d,n-(k-1)*d),c=(T-t+1)/(k-t+1),f=min(c,2+(t-2)/(k-t+1)),X=n,v=T;
 I l=max({m,t*d,n-(k-t)*d}),pl=p-S(n,m)+S(n,l);
 if(pl>0){
 I lo=l,hi=n;
 while(lo<hi){I mid=(lo+hi)/2;if(S(mid,l)>=pl)hi=mid;else lo=mid+1;}
 X=n-lo;v=X?min(T,1+(X+d-1)/d):0;}
 l=max(m,t*d);pl=p-S(n,m)+S(n,l);I w=(t-1)*d,rp=(k-t)*d+1;
 if(k>=2*t-1&&pl>0){
 I z0=cut(n,pl,w);
 if(pl<=S(n-rp,l)){
 I bp=(n+1-rp+root((n+1-rp)*(n+1-rp)-4*pl))/2,Q=pl-w*(bp+cut(n-rp,pl,w));
 I j=Q<=0?0:(root(8*Q-1)-1)/2;
 assert(Q<=0||(tri(j+1)>=Q&&tri(j)<Q));
 z0=max(z0,n-j);}
 X=min(X,z0);}
 I gam=min(b*c,(n-(t-1)*d)/(k-t+1));
 auto F=[&](I a,I lines,I r)->I{
 if(!a||!lines)return 0;
 I g=min(gam,lines*c),w=f*a,D=2*min((u-r)*w,(u-r)*a+(t-1)*g)+u*(g-1);
 I y=2*w-1+D;return min({lines*c*a,c*a+D,max(w,(y+root(y*y-4*w*(w-1)))/2)});};
 I z=min(X,v+u),Z=min(X,min(v,2*T-t)),B=max(z,Z);
 auto U=[&](I x){return min(c*x*X,f*X+F(B,x,0));};
 I A=max({F(z,b,0),U(1)+F(min(z,Z),b-1,1),Z>z?F(Z,b,0):0LL});
 total+=min(U(b),A);
 }
 return total;
}
I fees[258][8],H[8][14400];
void init(){
 for(int i=7;i<=162;i++)for(int j=1;j<=7;j++){cin>>fees[i][j];assert(fees[i][j]>0);}
 vector<int> pf[14400];int phi[14400];
 iota(phi,phi+14400,0);
 for(int p=2;p<14400;p++)if(pf[p].empty())for(int i=p;i<14400;i+=p){pf[i].push_back(p);phi[i]-=phi[i]/p;}
 for(int g=2;g<=998;g++){
 vector<int> div;for(int b=2;b<=g;b++)if(g%b==0)div.push_back(b);
 bool in[999]={};in[1]=true;
 auto dfs=[&](auto&& self,int i,int cost,int miss)->void{
 if(i==(int)div.size()){
 for(I q=2;q<=7;q++){
 I best=10000000;
 for(int pi:pf[g]){
 I loss=0;
 for(int b:div)if(in[b])for(int p:pf[b])if(p!=pi)loss+=min(2*q,(I)(998-g)*(b/p)/g);
 best=min(best,loss);}
 H[q][g]=max(H[q][g],q*miss-cost+best);}
 return;}
 int b=div[i];bool ok=true;
 for(int p:pf[b])if(!in[b/p])ok=false;
 self(self,i+1,cost,miss+(ok&&pf[b].size()>1));
 if(ok){in[b]=true;self(self,i+1,cost+phi[b],miss);in[b]=false;}
 };
 dfs(dfs,0,0,0);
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
bool tiny(I lo,I n){
 I top=root(729*n-1)/20,goal=tri(lo-1)-1,checks=0;
 I E[8][170]={};
 for(int j=2;j<=7;j++){vector<I> v;for(int g=1;g<n;g++){v.push_back(H[j][g]);if(2*g<n)v.push_back(H[j][g]);}
 sort(v.rbegin(),v.rend());for(int i=1;i<=top;i++)E[j][i]=E[j][i-1]+v[i-1];}
 for(I r=4;r<=top;r++){
 I gp=Gsmall(n,r),P=min(S(n,4),S(n,r)+tri(r-2));
 for(I s=r;s<=top;s++){
 I W[8]={};for(int q=1;q<=7;q++)for(I i=0;i<r;i++){I t=i?r-1:s;W[q]+=t*(n-i-2)-tri(t-1)+E[q][t];}
 for(I p=max(0LL,goal+1-gp-W[1]);p<=P;){
 I C=W[1],u=max(0LL,root(4*p)-1),T=(12*(n*(n-1)*(n-2)/6-(n-1)*(n-1)/4)+min(0LL,(u+1)*(u+1)*(u+1)+12*u*n+3*n*n+2*n-12*u*p))/12;
 if(r>=7)for(int stage=0;stage<2;stage++){
 I m=stage?s:r,X=stage?s*(n-2)-tri(s-1):n,pp=max(0LL,p-(stage?S(n,4)-S(n,s):tri(r-2)));
 I a=0,ex=0;
 for(int j=1;j<=7&&C+gp+P>goal;j++){
 if(j>1){I cap=min(C,L(n,m,j-1,pp));a+=cap;ex+=cap*(fees[m][j]-fees[m][j-1]);}
 C=min({C,(W[j]+a+X*(j-1))/j,X+(T+ex)/fees[m][j]});}}
 I end=min(P,goal-gp-C);if(end<p){if(lo==n)cerr<<"FAIL "<<n<<" "<<r<<" "<<s<<" "<<p<<" "<<p-end<<endl;return false;}
 checks++;p=end+1;
 }}}
 cout<<lo<<" "<<n<<" "<<checks<<endl;return true;
}
void recur(I a,I b){if(tiny(a,b))return;if(a==b)exit(1);I c=(a+b)/2;recur(a,c);recur(c+1,b);}
int main(){init();for(I a=820;a<1000;a+=5)recur(a,a+4);}
