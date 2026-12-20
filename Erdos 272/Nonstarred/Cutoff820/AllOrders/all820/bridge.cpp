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
I fees[256][6],H[6][14400];
void init(){
 for(int i=7;i<=162;i++)for(int j=1;j<=5;j++){cin>>fees[i][j];assert(fees[i][j]>0);}
 vector<int> pf[14400];int phi[14400];
 iota(phi,phi+14400,0);
 for(int p=2;p<14400;p++)if(pf[p].empty())for(int i=p;i<14400;i+=p){pf[i].push_back(p);phi[i]-=phi[i]/p;}
 for(int b=2;b<14400;b++)for(int g=b;g<14400;g+=b){
 I rho=find(pf[g].begin(),pf[g].end(),pf[b][0])-pf[g].begin(),eta=pf[b].size()-(pf[g][0]==pf[b][0]);
 for(I q=2;q<=5;q++)H[q][g]+=max(0LL,q*(rho+2*eta)-phi[b]);}
}
I nonunit(I n,I k){I sum=0;for(I d=2;d*(k-1)<n;d++)sum+=S((n-1)/d+1,k);return sum;}
bool group(I lo,I n){
 I s=root(729*n-1)/20,goal=tri(lo-1)-1,P=S(n,4),checks=0;
 I E[6][170]={};
 for(int j=2;j<=5;j++){vector<I> v;for(int g=1;g<n;g++){v.push_back(H[j][g]);if(2*g<n)v.push_back(H[j][g]);}
 sort(v.rbegin(),v.rend());for(int i=1;i<=s;i++)E[j][i]=E[j][i-1]+v[i-1];}
 for(I r=4;r<=s;r++){
 I gp=min(nonunit(n,4),nonunit(n,r)+r*(r-1)*(r-2)/6);
 I W[6]={};for(int q=1;q<=5;q++)for(I i=0;i<r;i++){I t=i?r-1:s;W[q]+=t*(n-i-2)-tri(t-1)+E[q][t];}
 for(I p=0;p<=P;){
 I C=W[1],u=max(0LL,root(4*p)-1),T=(12*(n*(n-1)*(n-2)/6-(n-1)*(n-1)/4)+min(0LL,(u+1)*(u+1)*(u+1)+12*u*n+3*n*n+2*n-12*u*p))/12;
 I a=0,ex=0;
 for(int j=1;j<=5&&r>=7&&C+gp+P>goal;j++){
 if(j>1){I cap=min(W[1],L(n,r,j-1,max(0LL,p-P+S(n,r))));a+=cap;ex+=cap*(fees[r][j]-fees[r][j-1]);}
 C=min({C,(W[j]+a+n*(j-1))/j,n+(T+ex)/fees[r][j]});}
 I end=min(P,goal-gp-C);if(end<p){if(lo==n)cerr<<"FAIL "<<n<<" "<<r<<" "<<p<<" "<<p-end<<endl;return false;}
 checks++;p=end+1;
 }}
 cout<<lo<<" "<<n<<" "<<checks<<endl;return true;
}
void split(I a,I b){if(group(a,b))return;if(a==b)exit(1);I c=(a+b)/2;split(a,c);split(c+1,b);}
int main(){init();for(I a=1000;a<14400;){I b=min(14399LL,a+a/32);split(a,b);a=b+1;}return 0;}
