#include <map>
#include <array>
using Tab=array<array<I,170>,8>;
map<I,Tab> tabs;
map<pair<I,I>,I> gs;
#ifdef DIRECT
const int J=7,Q=7;
#else
const int J=7,Q=5;
#endif
Tab& tab(I n){
 if(tabs.count(n))return tabs[n];
 auto& E=tabs[n];
#ifdef DIRECT
 auto& H=HH[n>840];
#else
 auto& H=HH[n>1499];
#endif
 for(int j=2;j<=J;j++){vector<I> v;for(int g=1;g<n;g++){v.push_back(H[j][g]);if(2*g<n)v.push_back(H[j][g]);}
 sort(v.rbegin(),v.rend());for(int i=1;i<=162;i++)E[j][i]=E[j][i-1]+v[i-1];}
 return E;
}

using Z=__int128;
const I B=1000000000LL;
I down(Z x,I y){return x>=0?x/y:-((-x+y-1)/y);}
I up(Z x,I y){return -down(-x,y);}
I G(I n,I r){
 auto key=make_pair(n,r);
 if(!gs.count(key)){
#ifdef DIRECT
 gs[key]=Gsmall(n,r);
#else
 gs[key]=min(nonunit(n,4),nonunit(n,r)+r*(r-1)*(r-2)/6);
#endif
 }
 return gs[key];
}
#include "audit.inc"
