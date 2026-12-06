// Independent replay. Does not invoke or trust the search generator.
#include <bits/stdc++.h>
using namespace std;
using R128=__uint128_t;
int rcount(R128 x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
vector<array<R128,16>> make_resources(int n,const vector<bool>& ap){
 vector<array<R128,16>> out(1<<n);
 for(int m=0;m<n;m++){
  int flag=1<<m,idx=0;vector<int> id(1<<n,-1),large;
  vector<pair<int,int>> bad;
  for(int x=1;x<(1<<n);x++)if(x&flag){int k=__builtin_popcount((unsigned)x);
   if(k<=3){id[x]=idx++;if(!ap[x]){int i=__builtin_ctz((unsigned)x),j=__builtin_ctz((unsigned)(x&(x-1))),k=31-__builtin_clz((unsigned)x);int h=0,d=gcd(j-i,k-i);for(int z=i;z<=k;z+=d)h|=1<<z;bad.emplace_back(x,h);}}
   else if(ap[x])large.push_back(x);
  }
  vector<int> assigned(idx,0),label(1<<n,-1);
  function<bool(int,vector<bool>&)> aug=[&](int x,vector<bool>& seen){for(auto [t,h]:bad)if((x&t)==t&&!seen[id[t]]){int j=id[t];seen[j]=true;if(!assigned[j]||aug(assigned[j],seen)){assigned[j]=x;return true;}}return false;};
  for(int x:large){vector<bool> seen(idx);aug(x,seen);}
  for(int j=0;j<idx;j++)if(assigned[j])label[assigned[j]]=j;
  for(int x:large)if(label[x]<0)label[x]=idx++;
  if(idx>128||idx>1+n*(n-1)/2+min(m,n-1-m)/2)throw runtime_error("resource partition too large");
  for(int x=1;x<(1<<n);x++)if((x&flag)&&ap[x]){int j=id[x]>=0?id[x]:label[x];if(j<0)throw runtime_error("missing AP resource");out[x][m]=R128(1)<<j;}
  for(auto [t,h]:bad){int remaining=((1<<n)-1)^t;for(int s=remaining;;s=(s-1)&remaining){int x=s|t;if((x&h)!=h)out[x][m]|=R128(1)<<id[t];if(!s)break;}}
  for(int x=1;x<(1<<n);x++)if((x&flag)&&!out[x][m])throw runtime_error("missing resource");
 }
 return out;
}

int avoider_capacity(int n,int m,int q){
 int c=((1<<n)-1)^((1<<m)|q), missing=__builtin_popcount((unsigned)c), good=0,g=0;
 for(int i=0;i<n;i++)if(c>>i&1)for(int j=i+1;j<n;j++)if(c>>j&1){
  int x=min({i,j,m}),z=max({i,j,m}),y=i+j+m-x-z;
  good+=(x+z==2*y);
 }
 for(int d=1;2*d<=min(m,n-1-m);d++){
  int w=(1<<(m-2*d))|(1<<(m-d))|(1<<(m+d))|(1<<(m+2*d));
  g+=__builtin_popcount((unsigned)(w&c))>=2;
 }
 return min(n*(n-1)/2-(missing>0),n*(n-1)/2-good-missing+g);
}

vector<array<int,16>> witness_weights(int n, const vector<bool>& ap){
  vector<array<int,16>> w(1<<n);
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
    int t=(1<<i)|(1<<j)|(1<<k),h=0,d=gcd(j-i,k-i);
    for(int a=i;a<=k;a+=d)h|=1<<a;
    if(t==h)continue;
    int remaining=((1<<n)-1)^t;
    for(int s=remaining;;s=(s-1)&remaining){int x=s|t;
      if((x&h)!=h){++w[x][i];++w[x][j];++w[x][k];}
      if(!s)break;
    }
  }
  for(int x=1;x<(1<<n);x++)if(!ap[x])for(int m=0;m<n;m++)if((x>>m&1)&&w[x][m]<1)throw runtime_error("missing witness");
  return w;
}
 constexpr int M=8192;using B=bitset<M>; using D=bitset<512>;
void check(bool b){if(!b)throw runtime_error("invalid certificate");}

// Reduce against all mandatory requirements at the root. At deeper nodes
// limit expensive support checks to small requirements. Both are necessary
// conditions for a maximal completion.
void propagate(B& V,B& X,B H, const vector<B>& req,const vector<B>& adj, int N){
 int depth=H.count();
 if(depth>8)return;
 for(int round=0;round<(depth==0?8:2);round++){
  B before=V;
  vector<pair<int,int>> small;
  for(int j=0;j<(int)req.size();j++)if(!(H&req[j]).any()){
   int k=(V&req[j]).count();
   if(!k){X|=V;V.reset();return;}
   if(depth==0||k<=24)small.emplace_back(k,j);
  }
  sort(small.begin(),small.end());
  if(depth && small.size()>8)small.resize(8);
  for(auto [k,j]:small){
   B support, R=V&req[j];
   for(int v=R._Find_first();v<M;v=R._Find_next(v)){
    support|=adj[v];support.set(v);
    if((V&~support).none())break;
   }
   B remove=V&~support;V&=support;X|=remove;
   if(V.none())return;
  }
  // Two jointly compatible witnesses must support each remaining member.
  int limit=min((int)small.size(),depth==0?12:5);
  for(int i=0;i<limit;i++)for(int j=i+1;j<limit;j++){
   B R=V&req[small[i].second],S=V&req[small[j].second];
   if(R.count()*S.count()>1024)continue;
   B support;
   for(int u=R._Find_first();u<M;u=R._Find_next(u)){
    B Nu=adj[u];Nu.set(u);B candidates=S&Nu;
    for(int v=candidates._Find_first();v<M;v=candidates._Find_next(v)){
     B Nv=adj[v];Nv.set(v);support|=Nu&Nv;
     if((V&~support).none())break;
    }
    if((V&~support).none())break;
   }
   B remove=V&~support;V&=support;X|=remove;
   if(V.none())return;
  }
  if(V==before)break;
 }
}


int infra_bound(const vector<B>& cls,const vector<B>& adj,int slack){
 int k=cls.size();vector<bool> used(k);int saved=0;
 // Prefer the small classes at the end of the greedy coloring.
 for(int e=k-1;e>=0;e--){
  if(used[e]||cls[e].count()>6)continue;
  bool found=false;
  for(int i=k-1;i>=0&&!found;i--){
   if(i==e||used[i])continue;
   B joint;bool valid=true;
   for(int u=cls[e]._Find_first();u<M;u=cls[e]._Find_next(u)){
    B neighbors=adj[u]&cls[i];
    if(neighbors.count()>1){valid=false;break;}
    int v=neighbors._Find_first();if(v<M)joint|=adj[u]&adj[v];
   }
   if(!valid)continue;
   for(int j=k-1;j>=0;j--)if(j!=e&&j!=i&&!used[j]&&!(joint&cls[j]).any()){
    used[e]=used[i]=used[j]=true;found=true;++saved;break;
   }
  }
  if(saved>slack)break;
 }
 return k-saved;
}



struct Exceptional { int len,start,vertex; vector<int> forced; };
vector<Exceptional> make_exceptionals(const vector<int>& a,const vector<bool>& ap){
 vector<int> index(1<<15,-1); for(int v=0;v<(int)a.size();v++)index[a[v]]=v;
 vector<Exceptional> out;
 for(int v=0;v<(int)a.size();v++)if(ap[a[v]]){
  int s=a[v],len=__builtin_popcount((unsigned)s),i=__builtin_ctz((unsigned)s);
  if(len!=9&&len!=10&&len!=13)continue;
  Exceptional e{len,i,v,{v}};
  if(len==10){e.forced.push_back(index[(1<<(i+3))|(1<<(i+6))]);}
  else{
   int alt=0;for(int j=0;j<len;j+=2)alt|=1<<(i+j);
   e.forced.push_back(index[alt]);
   int lo=s^(1<<i),hi=s^(1<<(i+len-1));
   e.forced.push_back(index[lo]);e.forced.push_back(index[hi]);e.forced.push_back(index[lo&hi]);
  }
  out.push_back(move(e));
 }
 sort(out.begin(),out.end(),[](auto& x,auto& y){return tie(x.len,x.start)<tie(y.len,y.start);});return out;
}
vector<B> compressed_columns(const vector<Exceptional>& es,const B& available){
 vector<int> nine[2],thirteen[2];vector<pair<int,int>> ten;vector<B> out;
 for(auto& e:es){bool supported=true;for(int v:e.forced)if(v<0||!available[v]){supported=false;break;}
  if(!supported)continue;
  if(e.len==9)nine[e.start%2].push_back(e.vertex);
  else if(e.len==13)thirteen[e.start%2].push_back(e.vertex);
  else ten.emplace_back(e.start,e.vertex);
 }
 auto zip=[&](vector<int>* parity){for(size_t i=0;i<max(parity[0].size(),parity[1].size());i++){
  B b;for(int p=0;p<2;p++)if(i<parity[p].size())b.set(parity[p][i]);out.push_back(b);
 }};
 zip(thirteen);
 bool needsTwo=false;for(auto [i,v]:ten)for(auto [j,w]:ten)if(j-i==3)needsTwo=true;
 B t[2];for(auto [i,v]:ten)t[needsTwo?(i/3)%2:0].set(v);
 for(B b:t)if(b.any())out.push_back(b);
 zip(nine);return out;
}
void rebuild_rank(vector<B>& rankcols,const vector<B>& rankbase,const vector<Exceptional>& es,const B& available,int& rankdef){
 rankcols=rankbase;for(B b:compressed_columns(es,available))rankcols.push_back(b);rankdef=(int)rankcols.size()-111;
}

constexpr int SCALE=65536;
vector<int> make_kernel_weights(int n,const vector<bool>& ap,bool direct){
 int U=1<<n;vector<int> mu={0,1,-1,-1,0,-1,1,-1,0,0,1,-1,0,-1,1};vector<int> g(U),w(U);
 if(n!=15)throw runtime_error("spectral n");
 if(direct){for(int p=1;p<U;p++)if(ap[p]&&__builtin_popcount((unsigned)p)>=2){int c=mu[__builtin_popcount((unsigned)p)-1],r=(U-1)^p;if(c)for(int t=r;;t=(t-1)&r){g[t|p]+=c;if(!t)break;}}}
 else {for(int p=1;p<U;p++)if(ap[p]&&__builtin_popcount((unsigned)p)>=2)g[p]=mu[__builtin_popcount((unsigned)p)-1];for(int i=0;i<n;i++)for(int p=0;p<U;p++)if(p>>i&1)g[p]+=g[p^(1<<i)];}
 for(int p=1;p<U;p++){g[p]+=1-__builtin_popcount((unsigned)p);if(g[p]<0||(g[p]==0)!=ap[p])throw runtime_error("spectral kernel");w[p]=ap[p]?SCALE:(SCALE+g[p]-1)/g[p];}return w;
}
// Each group is independent, and ordered by nonincreasing weight.
vector<vector<int>> weighted_classes(B V,const vector<int>& a,const vector<B>& adj,const vector<int>& w){
 vector<int> order;for(size_t v=V._Find_first();v<V.size();v=V._Find_next(v))order.push_back(v);
 sort(order.begin(),order.end(),[&](int i,int j){return w[a[i]]>w[a[j]]||(w[a[i]]==w[a[j]]&&a[i]<a[j]);});
 vector<B> classes;vector<vector<int>> out;
 for(int v:order){size_t j=0;for(;j<classes.size();j++)if((classes[j]&adj[v]).none())break;if(j==classes.size()){classes.emplace_back();out.emplace_back();}classes[j].set(v);out[j].push_back(v);}return out;
}
int sum_weight(B H,const vector<int>& a,const vector<int>& w,int limit){int s=0;for(size_t v=H._Find_first();v<H.size()&&s<limit;v=H._Find_next(v))s+=w[a[v]];return s;}
void spectral_root(B& V,B& X,const vector<B>& req,const vector<B>& rankbase,const vector<int>& a,const vector<B>& adj,const vector<int>& w){
 int d=(int)rankbase.size()-111,N=a.size(),m=rankbase.size()-2;B apverts;
 for(int i=0;i<N;i++){int prev=-1,step=0;bool ok=true;for(int j=0;j<15;j++)if(a[i]>>j&1){if(prev>=0){if(step&&j-prev!=step)ok=false;else if(!step)step=j-prev;}prev=j;}if(ok)apverts.set(i);}
 vector<B> closed=adj;for(int i=0;i<N;i++)closed[i].set(i);
 auto deficits=[&](B support,int threshold){vector<int> out(N);B as=support&apverts,cover;
  for(size_t v=as._Find_first();v<as.size();v=as._Find_next(v)){cover|=closed[v];if((V&~cover).none())break;}
  B target=V&~cover;if(target.none())return out;
  auto cls=weighted_classes(support&~apverts,a,adj,w);
  for(size_t v=target._Find_first();v<target.size();v=target._Find_next(v)){int cap=0;for(auto& cl:cls){for(int u:cl)if(closed[v][u]){cap+=w[a[u]];break;}if(cap>=threshold)break;}out[v]=max(0,threshold-cap);}
  return out;
 };
 for(;;){B before=V;vector<vector<int>> ds;vector<int> sum(N);
  for(int i=0;i<m;i++){ds.push_back(deficits(rankbase[i+2]&V,SCALE));for(size_t v=V._Find_first();v<V.size();v=V._Find_next(v))sum[v]+=ds.back()[v];}
  struct Edge {int i,j;vector<int> delta;};vector<Edge> edges;
  vector<vector<int>> edgeid(m,vector<int>(m,-1));
  auto add_edge=[&](int i,int j){if(edgeid[i][j]>=0)return;auto delta=deficits((rankbase[i+2]^rankbase[j+2])&V,2*SCALE);if(none_of(delta.begin(),delta.end(),[](int x){return x>0;}))return;edgeid[i][j]=edgeid[j][i]=edges.size();edges.push_back({i,j,move(delta)});};
  for(int i=105;i<m;i++)for(int j=0;j<i;j++)if(j>=105||(rankbase[i+2]&~rankbase[j+2]).none())add_edge(i,j);
  for(int i=105;i<m;i++)for(int j=0;j<105;j++)if(edgeid[i][j]>=0)for(int k=0;k<j;k++)if(edgeid[i][k]>=0){auto& x=edges[edgeid[i][j]].delta;auto& y=edges[edgeid[i][k]].delta;bool useful=false;for(size_t v=V._Find_first();v<V.size();v=V._Find_next(v))if(x[v]&&y[v]){useful=true;break;}if(useful)add_edge(j,k);}
  struct Tri{int i,j,k,e,f,g;};vector<Tri> tris;
  for(int i=105;i<m;i++)for(int j=0;j<i;j++)if(edgeid[i][j]>=0)for(int k=0;k<j;k++)if(edgeid[i][k]>=0&&edgeid[j][k]>=0)tris.push_back({i,j,k,edgeid[i][j],edgeid[i][k],edgeid[j][k]});
  struct Choice{int gain,i,j,k;};B gone;
  for(size_t v=V._Find_first();v<V.size();v=V._Find_next(v)){vector<Choice> choices;
   for(auto& e:edges){int gain=e.delta[v]/2-ds[e.i][v]-ds[e.j][v];if(gain>0)choices.push_back({gain,e.i,e.j,-1});}
   for(auto& t:tris){int gain=(edges[t.e].delta[v]+edges[t.f].delta[v]+edges[t.g].delta[v])/3-ds[t.i][v]-ds[t.j][v]-ds[t.k][v];if(gain>0)choices.push_back({gain,t.i,t.j,t.k});}
   sort(choices.begin(),choices.end(),[](auto a,auto b){return tie(a.gain,a.i,a.j,a.k)>tie(b.gain,b.i,b.j,b.k);});bitset<128> used;
   for(auto c:choices)if(!used[c.i]&&!used[c.j]&&(c.k<0||!used[c.k])){sum[v]+=c.gain;used.set(c.i);used.set(c.j);if(c.k>=0)used.set(c.k);}
   if(sum[v]>d*SCALE)gone.set(v);
  }
  V&=~gone;X|=gone;
  for(B r:req){r&=V;B support;for(size_t v=r._Find_first();v<r.size();v=r._Find_next(v)){support|=closed[v];if((V&~support).none())break;}B drop=V&~support;V&=support;X|=drop;if(V.none())break;}
  if(V==before||V.none())return;
 }
}
bool spectral_close(B V,B H,const vector<B>& rankbase,const vector<int>& a,const vector<B>& adj,const vector<int>& w,const vector<bool>& ap){
 int d=(int)rankbase.size()-111,deficit=0;
 for(size_t i=107;i<rankbase.size();i++){
  int cap=sum_weight(H&rankbase[i],a,w,SCALE);if(cap>=SCALE)continue;
  for(auto& cl:weighted_classes(V&rankbase[i],a,adj,w)){cap+=w[a[cl[0]]];if(cap>=SCALE)break;}
  deficit+=max(0,SCALE-cap);if(deficit>d*SCALE)return true;
 }
 // With full column rank, a core-core contrast must have weight >=2,
 // unless an AP distinguishes its two columns.
 if(d==0)for(size_t i=107;i<rankbase.size();i++)for(size_t j=i+1;j<rankbase.size();j++){
  B s=rankbase[i]^rankbase[j],support=s&(H|V);bool hasAP=false;
  for(size_t u=support._Find_first();u<support.size();u=support._Find_next(u))if(ap[a[u]]){hasAP=true;break;}
  if(hasAP)continue;
  int cap=sum_weight(H&s,a,w,2*SCALE);if(cap>=2*SCALE)continue;
  for(auto& cl:weighted_classes(V&s,a,adj,w)){cap+=w[a[cl[0]]];if(cap>=2*SCALE)break;}
  if(cap<2*SCALE)return true;
 }return false;
}

struct Checker{vector<int> sw;int n,T,N;int rankdef=-1; vector<B> rankcols,rankbase;vector<Exceptional> exceptions;bool propagation=false; vector<array<int,16>> ww; vector<array<R128,16>> resources; vector<int>a,cores,freeAP,need,qm;vector<B>adj,req,qual;vector<bool>ap; vector<int> aps,apos; vector<D> sub,through; vector<B> avoid; D base; vector<B> dyreq; long long nodes=0;ifstream in;
 bool isap(int x){if(!x)return false;int last=-1,d=-1;for(int i=0;i<n;i++)if(x>>i&1){if(last>=0){if(d<0)d=i-last;else if(i-last!=d)return false;}last=i;}return true;}
 B setof(function<bool(int)> f){B z;for(int i=0;i<N;i++)if(f(a[i]))z.set(i);return z;}
 Checker(string path):in(path){int mask,exact,pat;check(bool(in>>n>>mask>>exact>>pat));check(n==15&&exact==22);T=1+n*(n-1)/2+4;ap.resize(1<<n);for(int x=1;x<(1<<n);x++)if((ap[x]=isap(x))&&__builtin_popcount((unsigned)x)==7)cores.push_back(x);check(mask>=0&&mask<(1<<(int)cores.size())&&__builtin_popcount((unsigned)mask)>=4);sw=make_kernel_weights(n,ap,true);ww=witness_weights(n,ap);resources=make_resources(n,ap);int forbidden=exact==1?((1<<(int)cores.size())-1)^mask:0;propagation=exact==3||exact==5||exact==22;if(exact>=2){check(bool(in>>forbidden));check(forbidden>=0&&forbidden<(1<<(int)cores.size())&&!(mask&forbidden)&&pat==-1);}vector<int>cs,forbid;for(int i=0;i<(int)cores.size();i++){if(mask>>i&1)cs.push_back(cores[i]);if(forbidden>>i&1)forbid.push_back(cores[i]);}check(pat>=-1&&pat<(1<<(int)cs.size()));string line;getline(in,line);getline(in,line);istringstream ss(line);int x;while(ss>>x)a.push_back(x);check(ss.eof());N=a.size();check(N<=M);vector<int>pool;for(x=1;x<(1<<n);x++){if(ap[x]&&(__builtin_popcount((unsigned)x)<=3||any_of(cs.begin(),cs.end(),[&](int c){return (x&c)==x;})))freeAP.push_back(x);if(__builtin_popcount((unsigned)x)<2)continue;bool ok=true;for(int c:cs)if((x&c)&&!ap[x&c])ok=false;if(exact)for(int c:forbid)if((x&c)==c)ok=false;if(pat>=0)for(int j=0;j<(int)cs.size();j++)if(pat>>j&1){if(x!=cs[j]&&!ap[x&cs[j]])ok=false;}else if(x==cs[j])ok=false;if(ok)pool.push_back(x);}auto sorted=a;sort(sorted.begin(),sorted.end());check(sorted==pool);adj.resize(N);for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(ap[a[i]&a[j]]){adj[i].set(j);adj[j].set(i);}for(int c:cs)req.push_back(setof([&](int x){return (x&c)==c;}));for(int d:freeAP)req.push_back(setof([&](int x){return x==d||!(x&d);}));if(exact)for(int c:forbid)req.push_back(setof([&](int x){return !ap[x&c];}));if(exact==5){check(n==15&&__builtin_popcount((unsigned)mask)==4&&(mask|forbidden)==(1<<(int)cores.size())-1);for(int k=0;k<=n-9;k++){int run=0;for(int j=0;j<(int)cores.size();j++)if(cores[j]==(127<<k)||cores[j]==(127<<(k+1))||cores[j]==(127<<(k+2)))run|=1<<j;check((mask&run)!=run);}vector<int> pos;for(int x=1;x<(1<<n);x++)if(__builtin_popcount((unsigned)x)==2)pos.push_back(x);for(int c:cs)pos.push_back(c);for(int p:pos)req.push_back(setof([&](int x){return (x&p)==p;}));for(int i=0;i<(int)pos.size();i++)for(int j=i+1;j<(int)pos.size();j++){int p=pos[i],q=pos[j];if(__builtin_popcount((unsigned)p)==2&&__builtin_popcount((unsigned)q)==2)continue;req.push_back(setof([&](int x){return ((x&p)==p)!=((x&q)==q);}));}}if(exact==22){check(n==15&&(mask|forbidden)==(1<<(int)cores.size())-1);rankcols.push_back(B{});rankcols.push_back(setof([](int x){return true;}));for(int x=1;x<(1<<n);x++)if(__builtin_popcount((unsigned)x)==2)rankcols.push_back(setof([&](int y){return (y&x)==x;}));for(int c:cs)rankcols.push_back(setof([&](int y){return (y&c)==c;}));for(int x=1;x<(1<<n);x++)if(ap[x]&&(__builtin_popcount((unsigned)x)==11||__builtin_popcount((unsigned)x)==15)){B b=setof([&](int y){return (y&x)==x;});if(b.any())rankcols.push_back(b);}rankbase=rankcols;exceptions.clear();rebuild_rank(rankcols,rankbase,exceptions,rankcols[1],rankdef);check(rankdef>=0&&rankcols.size()<=256);if(!rankdef){for(int i=2;i<(int)rankcols.size();i++)req.push_back(rankcols[i]);for(int i=2;i<(int)rankcols.size();i++)for(int j=max(i+1,107);j<(int)rankcols.size();j++)req.push_back(rankcols[i]^rankcols[j]);}}if(pat>=0)for(int j=0;j<(int)cs.size();j++)req.push_back(setof([&](int x){return pat>>j&1?x==cs[j]:!(x&cs[j]);}));for(int x:a)qm.push_back(binary_search(freeAP.begin(),freeAP.end(),x)?(1<<n)-1:((1<<n)-1)^x);for(int m=0;m<n;m++){int f=0;for(int d:freeAP)f+=(d>>m)&1;need.push_back(T-(1+n*(n-1)/2+min(m,n-1-m)/2)+f);B b;for(int i=0;i<N;i++)if(qm[i]>>m&1)b.set(i);qual.push_back(b);} for(int x=1;x<(1<<n);x++)if(ap[x])aps.push_back(x);check(aps.size()<=512);through.resize(n);avoid.resize(n);sub.resize(N);apos.resize(aps.size(),-1);for(int j=0;j<(int)aps.size();j++){int x=aps[j];if(binary_search(freeAP.begin(),freeAP.end(),x))base.set(j);for(int m=0;m<n;m++)if(x>>m&1)through[m].set(j);for(int v=0;v<N;v++){if((a[v]&x)==x)sub[v].set(j);if(a[v]==x)apos[j]=v;}}for(int m=0;m<n;m++)avoid[m]=setof([&](int x){return !(x>>m&1);});for(int d:aps)dyreq.push_back(setof([&](int x){return x==d||!(x&d);})); }
 B rank_forest(int count,B V,B H){check(rankdef>=0&&count==rankdef+1);vector<int> parent(rankcols.size());iota(parent.begin(),parent.end(),0);auto root=[&](int i){while(parent[i]!=i)i=parent[i];return i;};B hit;for(int t=0;t<count;t++){char tag;int e;check(bool(in>>tag>>e)&&tag=='e'&&e>=0);int i=e/256,j=e%256;check(i>=0&&i<j&&j<(int)rankcols.size()&&root(i)!=root(j));parent[root(j)]=root(i);B diff=rankcols[i]^rankcols[j];check(!(H&diff).any());hit|=V&diff;}return hit;}
 void replay(B V,B X,B H){nodes++;char tag;int j;check(bool(in>>tag>>j));int left=T-H.count();if(H.none())spectral_root(V,X,req,rankbase,a,adj,sw);if(propagation)propagate(V,X,H,req,adj,N); D covered=base;vector<int> non(n);for(int v=H._Find_first();v<M;v=H._Find_next(v)){covered|=sub[v];if(!ap[a[v]])for(int m=0;m<n;m++)non[m]+=ww[a[v]][m];}B freev;for(int j=covered._Find_first();j<512;j=covered._Find_next(j))if(apos[j]>=0)freev.set(apos[j]);vector<int> budget(n);vector<D> eligibleAP=through;vector<B> qual(n);for(int m=0;m<n;m++){budget[m]=1+n*(n-1)/2+min(m,n-1-m)/2-(int)(covered&through[m]).count()-non[m];for(int v=H._Find_first();v<M;v=H._Find_next(v))if(!(a[v]>>m&1)){
   int q=a[v];D allowed=through[m];
   for(int j=allowed._Find_first();j<512;j=allowed._Find_next(j))if(!(aps[j]&q))allowed.reset(j);
   int b=avoider_capacity(n,m,q)-(int)(covered&allowed).count()-non[m];
   if(b<budget[m]){budget[m]=b;eligibleAP[m]=allowed;}
  }qual[m]=avoid[m]|freev;}if(tag=='K'){check(j>=0&&j<n&&budget[j]<0);return;}for(int m=0;m<n;m++){check(budget[m]>=0);if(budget[m]==0){B removed=V&~qual[m];V&=qual[m];X|=removed;}}for(int m=0;m<n;m++){B z=V&~avoid[m];for(int v=z._Find_first();v<M;v=z._Find_next(v)){D newly=sub[v]&eligibleAP[m]&~covered;int cost=newly.count()+ww[a[v]][m];if(cost>budget[m]){V.reset(v);X.set(v);}}}array<R128,16> occupied{},available{};
 for(int j=covered._Find_first();j<512;j=covered._Find_next(j))for(int m=0;m<n;m++)occupied[m]|=resources[aps[j]][m];
 for(int v=H._Find_first();v<M;v=H._Find_next(v))if(!ap[a[v]])for(int m=0;m<n;m++)occupied[m]|=resources[a[v]][m];
 for(int v=V._Find_first();v<M;v=V._Find_next(v))for(int m=0;m<n;m++)available[m]|=resources[a[v]][m];
 for(int m=0;m<n;m++){budget[m]=min(budget[m],rcount(available[m]&~occupied[m]));}
 check(left>0);if(tag=='F'){check(spectral_close(V,H,rankbase,a,adj,sw,ap));return;}if(tag=='Y'||tag=='z'||tag=='Z'){rebuild_rank(rankcols,rankbase,exceptions,V|H,rankdef);if(tag=='Y'){check(rankdef<0);return;}}B rankhit;if(tag=='z'||tag=='Z'){rankhit=rank_forest(j,V,H);if(tag=='Z'){check(rankhit.none());return;}check(rankhit.any());}if(tag=='W'){check(j>0&&j<(1<<n));B rem=V;int cap=0;for(int m=0;m<n;m++)if(j>>m&1){rem&=qual[m];cap+=budget[m];}int count=0;while(rem.any()){B avail=rem,c;while(avail.any()){int v=avail._Find_first();check(!(c&adj[v]).any());c.set(v);rem.reset(v);avail.reset(v);avail&=~adj[v];}count++;}check(count+cap<left);return;}if(tag=='D'){check(j>=0&&j<(int)aps.size()&&covered[j]&&!(dyreq[j]&(H|V)).any());return;}if(tag=='S'){check((int)V.count()<left);return;}if(tag=='R'){check(j>=0&&j<(int)req.size()&&!(req[j]&(H|V)).any());return;}if(tag=='P'){check(j>=0&&j<N&&(V|X)[j]&&!(V&~adj[j]).any());return;}vector<B>cls;B rem=V;while(rem.any()){B avail=rem,c;while(avail.any()){int v=avail._Find_first();check(!(c&adj[v]).any());c.set(v);rem.reset(v);avail.reset(v);avail&=~adj[v];}cls.push_back(c);}if(tag=='C'){check((int)cls.size()<left);return;}if(tag=='I'){check(infra_bound(cls,adj,(int)cls.size()-left)<left);return;}auto sumcost=[&](int mask){vector<int> costs;int total=0;for(int m=0;m<n;m++)if(mask>>m&1)total+=budget[m];
 for(B cl:cls){int bestcost=100000;for(int v=cl._Find_first();v<M;v=cl._Find_next(v)){int cost=0;for(int m=0;m<n;m++)if(mask>>m&1)cost+=ap[a[v]]?(!freev[v]&&bool(a[v]>>m&1)):ww[a[v]][m];bestcost=min(bestcost,cost);}costs.push_back(bestcost);}if((int)costs.size()<left)return true;sort(costs.begin(),costs.end());return accumulate(costs.begin(),costs.begin()+left,0)>total;};
 if(tag=='J'){check(j>0&&j<(1<<n)&&sumcost(j));return;}vector<int>def;for(int m=0;m<n;m++)def.push_back(max(0,left-budget[m]));if(tag=='Q'){check(j>=0&&j<n);int cnt=0;for(B c:cls)cnt+=(c&qual[j]).any();check(cnt<def[j]);return;}if(tag=='U'){int sum=0;for(B c:cls){int mx=0;for(int v=c._Find_first();v<M;v=c._Find_next(v))mx=max(mx,(freev[v]?n:n-__builtin_popcount((unsigned)a[v])));sum+=mx;}check(sum<accumulate(def.begin(),def.end(),0));return;}B hit;if(tag=='z'){hit=rankhit;}else if(tag=='d'){check(j>=0&&j<(int)aps.size()&&covered[j]&&!(H&dyreq[j]).any());hit=V&dyreq[j];}else if(tag=='r'){check(j>=0&&j<(int)req.size()&&!(H&req[j]).any());hit=V&req[j];}else if(tag=='p'){check(j>=0&&j<N&&(V|X)[j]);hit=V&~adj[j];}else if(tag=='q'){check(j>=0&&j<n&&def[j]>0);vector<pair<int,int>>eligible;for(int i=0;i<(int)cls.size();i++){int k=(cls[i]&qual[j]).count();if(k)eligible.emplace_back(k,i);}sort(eligible.begin(),eligible.end());int r=eligible.size()-def[j]+1;check(r>=1&&r<=(int)eligible.size());for(int i=0;i<r;i++)hit|=cls[eligible[i].second]&qual[j];}else check(tag=='B');if(tag!='B')check(hit.any());for(int i=(int)cls.size()-1;i>=0;i--){if(tag=='B'&&i+1<left)break;B child=tag=='B'?cls[i]:cls[i]&hit;for(int v=child._Find_first();v<M;v=child._Find_next(v)){check(V[v]);B h=H;h.set(v);replay(V&adj[v],X&adj[v],h);V.reset(v);X.set(v);}}}
 long long run(){B V;for(int i=0;i<N;i++)V.set(i);replay(V,B{},B{});string extra;check(!(in>>extra));return nodes;}
};
int main(int argc,char**argv){long long total=0;for(int i=1;i<argc;i++){try{Checker c(argv[i]);auto k=c.run();total+=k;cout<<filesystem::path(argv[i]).stem().string()<<" "<<k<<endl;}catch(exception&e){cerr<<argv[i]<<": "<<e.what()<<endl;return 1;}}cout<<"VERIFIED "<<argc-1<<" certificates, "<<total<<" nodes\n";}
