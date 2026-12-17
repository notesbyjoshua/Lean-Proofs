#include <bits/stdc++.h>
using namespace std; using ll=long long;
ll tr(ll v){if(v<0)return 0;return (v+1)*(v+2)/2;}
ll R(int a,int b,int k){if(a<=0||b<=0)return 0;return 1LL*a*b-tr(k-2)+tr(k-2-a)+tr(k-2-b)-tr(k-2-a-b);}
ll S(int L,int k){if(L<=0)return 0;return R((L+1)/2,L/2+1,k);}
ll V(int n,int k){return 1LL*(k-1)*(n-3)-1LL*(k-1)*(k-2)/2;}
int main(){
ll cases=0, worst=-LLONG_MAX; int wn=0,wa=0,wb=0,ww=0;
for(int n=300;n<1000;n++){
 int N=n-1; ll D=1LL*n*N/2+1,Z=1LL*(n-2)*(n-3)/2,E=3*N/4;
 // For n>=676 use the same test anyway. Group equal (L,k) pitches.
 vector<vector<pair<int,int>>> groups(N+1);
 for(int w=0;w<=N;w++){
  // encode (L,k,count) by packing count into low 10 bits
  for(int d=2;d<=N/2;){
    int L=1+N/d,k=(w+d-1)/d;
    int end=min(N/2,N/(L-1));
    if(k>1)end=min(end,(w-1)/(k-1));
    if(k==0 && w!=0)abort();
    groups[w].push_back({(L<<10)|k,end-d+1});d=end+1;
  }
 }
 // precompute S for all possible lengths and sizes
 vector<vector<int>> tab(n+1,vector<int>(n+1));
 for(int l=1;l<=n;l++)for(int k=1;k<=l;k++)tab[l][k]=S(l,k);
 auto s=[&](int l,int k)->ll{if(l<=0||k>l)return 0;return tab[l][max(1,k)];};
 for(int b=3;b<=N;b++)for(int w=0;w<=N;w++){
  ll P=s(n,b)+s(n-w,3-w)-s(n-w,b-w),G=0;
  for(auto [lk,cnt]:groups[w]){
    int L=lk>>10,k=lk&1023;
    G+=cnt*(s(L,b)+s(L-k,3-k)-s(L-k,b-k));
  }
  ll O=R(w,n-w,b);
  ll B=N+G+V(n,3)+min(P+V(n,b),(2*(Z+E+O)+9LL*n)/4+N);
  int aa=3;
  for(int a=4;a<=min(8,b);a++){
   int da=a==4?2:max(3,a-3);
   ll Ea=a==4?E:5*N/2;
   ll Ax=Z+Ea+max(0,7-2*w)*n/2;
   ll bound=N+G+V(n,a)+min({P+V(n,b),P+(Ax-2*max(0LL,P-O))/da,(2*(Z+E+O)+9LL*n)/4});
   if(bound>B){B=bound;aa=a;}
  }
  cases+=min(8,b)-2;
  if(B-D>worst){worst=B-D;wn=n;wa=aa;wb=b;ww=w;}
  if(B>D){cerr<<"FAIL "<<n<<" "<<aa<<" "<<b<<" "<<w<<" "<<B-D<<endl;return 1;}
 }
 if(n%50==0)cout<<"PASS through "<<n<<" worst "<<worst<<" cases "<<cases<<endl;
}
cout<<"PASS "<<cases<<" comparisons; worst "<<worst<<" at "<<wn<<" "<<wa<<" "<<wb<<" "<<ww<<endl;
}
