#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <vector>
using namespace std;

constexpr int n=15, m=1<<n;
using V=vector<int>;
using VV=vector<V>;
array<bool,m> ap{};
long long found=0, split=0, tries=0;
V tokens;

bool compat(int a,int b) { return a==b || ap[a&b]; }
struct Palette { VV C; int size() const {return C.size();} };
Palette color(V const& pool,V const& order) {
  Palette out;
  for(int i:order) {
    int x=pool[i];
    auto pos=find_if(out.C.begin(),out.C.end(),[&](auto const& c){
      return all_of(c.begin(),c.end(),[&](int y){return !compat(x,y);});
    });
    if(pos==out.C.end()) out.C.push_back({x});
    else pos->push_back(x);
  }
  return out;
}
Palette best_color(V const& pool,int trial) {
  V deg(pool.size()), order(pool.size()), score(pool.size());
  for(int i=0;i<(int)pool.size();i++) for(int j=0;j<i;j++)
    if(compat(pool[i],pool[j])) { deg[i]++; deg[j]++; }
  iota(order.begin(),order.end(),0);
  Palette best;
  for(int mode=0;mode<trial;mode++) {
    if(mode<2)
      sort(order.begin(),order.end(),[&](int i,int j){
        if(deg[i]!=deg[j]) return deg[i]>deg[j];
        return mode?pool[i]>pool[j]:pool[i]<pool[j];
      });
    else if(mode==2) sort(order.begin(),order.end());
    else if(mode==3) sort(order.rbegin(),order.rend());
    else {
      mt19937 g(mode*19937);
      for(int i:order) score[i]=deg[i]+int(g()%((mode-3)*4));
      sort(order.begin(),order.end(),[&](int i,int j){return score[i]>score[j];});
    }
    auto c=color(pool,order);
    if(mode==0 || c.size()<best.size()) best=move(c);
    if(best.size()<110) break;
  }
  return best;
}
void out_color(Palette const& c) {
  tokens.push_back(0);
  tokens.push_back(c.size());
  for(auto const& cls:c.C) {
    tokens.push_back(cls.size());
    tokens.insert(tokens.end(),cls.begin(),cls.end());
  }
}
V adjacent(V const& pool,int a) {
  V out;
  copy_if(pool.begin(),pool.end(),back_inserter(out),[&](int x){return compat(a,x);});
  return out;
}
bool solve(V const& pool,int left) {
  tries++;
  if(tries>300000 || left<0) return false;
  auto c=best_color(pool,left>=14?28:8);
  if(c.size()<110) {
    out_color(c);
    found++;
    return true;
  }
  int a=0;
  V yes;
  for(int i=c.size()-1;i>=max(0,c.size()-8);i--) for(int x:c.C[i]) {
    auto v=adjacent(pool,x);
    if(v.size()==pool.size()) continue;
    if(!a || yes.size()>v.size()) { a=x; yes=move(v); }
  }
  if(!a) return false;
  split++;
  tokens.push_back(1);
  tokens.push_back(a);
  if(!solve(yes,left-1)) return false;
  V no;
  copy_if(pool.begin(),pool.end(),back_inserter(no),[&](int x){return a!=x;});
  return solve(no,left-1);
}

int main(int argc,char** argv) {
  for(int a=0;a<n;a++) {
    ap[1<<a]=true;
    for(int d=1;a+d<n;d++) {
      int s=1<<a;
      for(int b=a+d;b<n;b+=d) {s|=1<<b; ap[s]=true;}
    }
  }
  if(argc!=4) return 2;
  ifstream list(argv[1]);
  ofstream file(argv[2]);
  string line;
  int i=0, case_index=stoi(argv[3]);
  while(getline(list,line)) {
    if(i++!=case_index) continue;
    istringstream parse(line);
    V known;
    int x;
    while(parse>>x) known.push_back(x);
    V pool;
    for(int s=1;s<m;s++) if(__builtin_popcount(s)>=2 &&
      all_of(known.begin(),known.end(),[&](int x){return compat(s,x);})) pool.push_back(s);
    auto c=best_color(pool,8);
    if(c.size()<110) {
      tokens.push_back(0);
      out_color(c);
    } else {
      int point=-1;
      V avoid;
      for(int b=0;b<n;b++) if(all_of(known.begin(),known.end(),[&](int x){return x>>b&1;})) {
        V here;
        for(int x:pool) if(!(x>>b&1)) here.push_back(x);
        if(point==-1 || avoid.size()>here.size()) { point=b; avoid=move(here); }
      }
      if(point<0) return 2;
      tokens.push_back(1);
      tokens.push_back(point);
      tokens.push_back(avoid.size());
      for(int a:avoid) {
        tokens.push_back(a);
        if(!solve(adjacent(pool,a),32)) {
          cerr<<"failed "<<case_index<<" point "<<point<<" avoider "<<a<<" leaves "<<found<<" splits "<<split<<endl;
          return 1;
        }
      }
    }
    static const char alphabet[]="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    for(int t:tokens) file<<alphabet[t>>12]<<alphabet[(t>>6)&63]<<alphabet[t&63];
    file<<'\n';
    cout<<"case "<<case_index<<" pool "<<pool.size()<<" leaves "<<found<<" splits "<<split<<" tokens "<<tokens.size()<<endl;
  }
}
