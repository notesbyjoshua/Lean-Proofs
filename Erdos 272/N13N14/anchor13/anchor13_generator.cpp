#include <bits/stdc++.h>
using namespace std;
constexpr int N=13, L=8192, T=83;
using B=bitset<L>;
vector<bool> ap(1<<N);
vector<int> pool, anchor;
vector<B> adj, avoid(N);
vector<pair<char,int>> proof;
long long nodes;
int cap=3000000;
int interval(int a,int d,int len){int w=0;for(int i=0;i<len;i++)w|=1<<(a+i*d);return w;}
vector<int> anchors(int kind,int m,int d,int e){if(kind==0){vector<int> v;for(int k:{d,e}){v.push_back(interval(m-2*k,k,5));v.push_back((1<<m)|(1<<(m-2*k)));v.push_back((1<<m)|(1<<(m+2*k)));}return v;}int a=m;return {interval(a,1,9),interval(a,2,5),interval(a,1,8),interval(a+1,1,8),interval(a+1,1,7),interval(a,2,4),interval(a+2,2,4),interval(a+2,2,3)};}
bool dfs(B V,int h,int common){if(++nodes>cap)return false;int left=T-(int)anchor.size()-h;if(left<=0)return false;if((int)V.count()<left){proof.emplace_back('S',0);return true;}B hit;int best=L+1,arg=-1;for(int m=0;m<N;m++)if(common>>m&1){B z=V&avoid[m];int k=z.count();if(k==0){proof.emplace_back('A',m);return true;}if(k<best){best=k;arg=m;hit=z;}}
 vector<B> cls;B rem=V;while(rem.any()){B avail=rem,c;while(avail.any()){int v=avail._Find_first();c.set(v);rem.reset(v);avail.reset(v);avail&=~adj[v];}cls.push_back(c);}if((int)cls.size()<left){proof.emplace_back('C',0);return true;}bool use=best<=max(12,(int)V.count()/3);proof.emplace_back(use?'a':'B',use?arg:0);for(int j=(int)cls.size()-1;j>=0;j--){if(!use&&j+1<left)break;B z=use?cls[j]&hit:cls[j];for(int v=z._Find_first();v<L;v=z._Find_next(v)){if(!dfs(V&adj[v],h+1,common&pool[v]))return false;V.reset(v);}}return true;}
void run(int kind,int m,int d,int e){anchor=anchors(kind,m,d,e);pool.clear();for(int x=1;x<(1<<N);x++)if(__builtin_popcount((unsigned)x)>=2&&find(anchor.begin(),anchor.end(),x)==anchor.end()&&all_of(anchor.begin(),anchor.end(),[&](int a){return ap[a&x];}))pool.push_back(x);if(pool.size()>L)throw runtime_error("pool overflow");vector<pair<int,int>> degree;for(int x:pool){int s=0;for(int y:pool)s+=x!=y&&ap[x&y];degree.emplace_back(-s,x);}sort(degree.begin(),degree.end());for(int i=0;i<(int)pool.size();i++)pool[i]=degree[i].second;adj.assign(pool.size(),{});avoid.assign(N,{});for(int i=0;i<(int)pool.size();i++){for(int j=0;j<i;j++)if(ap[pool[i]&pool[j]]){adj[i].set(j);adj[j].set(i);}for(int p=0;p<N;p++)if(!(pool[i]>>p&1))avoid[p].set(i);}int common=(1<<N)-1;for(int a:anchor)common&=a;B V;for(int i=0;i<(int)pool.size();i++)V.set(i);proof.clear();nodes=0;bool ok=dfs(V,0,common);string name=to_string(kind)+"_"+to_string(m)+"_"+to_string(d)+"_"+to_string(e);if(ok){ofstream f(string(getenv("CERT_DIR")?getenv("CERT_DIR"):"anchor_certs")+"/"+name+".txt");f<<kind<<' '<<m<<' '<<d<<' '<<e<<'\n';for(int x:pool)f<<x<<' ';f<<'\n';for(auto [c,k]:proof)f<<c<<' '<<k<<'\n';}cout<<name<<','<<pool.size()<<','<<nodes<<','<<(ok?"excluded":"unresolved")<<endl;}
int main(){for(int a=0;a<N;a++){ap[1<<a]=true;for(int d=1;d<N-a;d++){int w=1<<a;for(int b=a+d;b<N;b+=d){w|=1<<b;ap[w]=true;}}}for(int m=0;m<N;m++)for(int e=2;m-2*e>=0&&m+2*e<N;e++)for(int d=1;d<e;d++)run(0,m,d,e);for(int a=0;a+8<N;a++)run(1,a,0,0);}
