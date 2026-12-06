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

const int L=8192; using B=bitset<L>;
vector<pair<char,int>> proof; void emit(char c,int x=0){proof.emplace_back(c,x);} int n,N,T; vector<array<int,16>> ww; vector<array<R128,16>> resources; long long nodes,cap; bool capped; vector<int> a,cores,freeap,qm,need,have,done; vector<B> adj,req,qual; vector<bool> ap; using D=bitset<512>; vector<int> aps,apidx,apos,non; vector<D> sub; vector<D> through; vector<B> avoid; D base; vector<B> dyreq; vector<int> dyhave;
int pc(int x){return __builtin_popcount((unsigned)x);}bool compat(int x,int y){return x!=y&&ap[x&y];}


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

vector<B> rankcols,rankbase; vector<Exceptional> exceptions; int rankdef;
void setup(int mask,int forbidden,int pat){vector<int> cs; for(int j=0;j<(int)cores.size();j++)if(mask>>j&1)cs.push_back(cores[j]); freeap.clear();a.clear();for(int x=1;x<(1<<n);x++){if(ap[x]&&(pc(x)<=3||any_of(cs.begin(),cs.end(),[&](int c){return (c&x)==x;})))freeap.push_back(x);if(pc(x)<2)continue;bool ok=true;for(int j=0;j<(int)cores.size();j++){int c=cores[j],y=c&x;if(mask>>j&1){if(y&&!ap[y])ok=false;}else if((forbidden>>j&1)&&y==c)ok=false;}if(pat>=0)for(int j=0;j<(int)cs.size();j++){int c=cs[j];if(pat>>j&1){if(x!=c&&!compat(x,c))ok=false;}else if(x==c)ok=false;}if(ok)a.push_back(x);}N=a.size();if(N>L)throw runtime_error("pool too big");vector<pair<int,int>> ds;for(int x:a){int d=0;for(int y:a)d+=compat(x,y);ds.emplace_back(-d,x);}sort(ds.begin(),ds.end());for(int i=0;i<N;i++)a[i]=ds[i].second;adj.assign(N,{});for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(compat(a[i],a[j])){adj[i].set(j);adj[j].set(i);}req.clear();auto add=[&](auto f){B b;for(int i=0;i<N;i++)if(f(a[i]))b.set(i);req.push_back(b);};for(int c:cs)add([&](int x){return (x&c)==c;});for(int d:freeap)add([&](int x){return x==d||!(x&d);});for(int j=0;j<(int)cores.size();j++)if(forbidden>>j&1){int c=cores[j];add([&](int x){return !ap[x&c];});}if(n!=15||pc(mask)<4||(mask|forbidden)!=(1<<(int)cores.size())-1)throw runtime_error("rank conditions need exact n=15 mask");rankcols.clear();rankcols.push_back(B{});rankcols.push_back(B{});for(int i=0;i<N;i++)rankcols[1].set(i);for(int x=1;x<(1<<n);x++)if(pc(x)==2){B b;for(int i=0;i<N;i++)if((a[i]&x)==x)b.set(i);rankcols.push_back(b);}for(int c:cs){B b;for(int i=0;i<N;i++)if((a[i]&c)==c)b.set(i);rankcols.push_back(b);}for(int x=1;x<(1<<n);x++)if(ap[x]&&(pc(x)==11||pc(x)==15)){B b;for(int i=0;i<N;i++)if((a[i]&x)==x)b.set(i);if(b.any())rankcols.push_back(b);}rankbase=rankcols;exceptions.clear();rebuild_rank(rankcols,rankbase,exceptions,rankcols[1],rankdef); if(rankcols.size()>256)throw runtime_error("rank column overflow"); if(!rankdef){for(int i=2;i<(int)rankcols.size();i++)req.push_back(rankcols[i]);for(int i=2;i<(int)rankcols.size();i++)for(int j=max(i+1,107);j<(int)rankcols.size();j++)req.push_back(rankcols[i]^rankcols[j]);}if(pat>=0)for(int j=0;j<(int)cs.size();j++)if(pat>>j&1){int c=cs[j];add([&](int x){return x==c;});}else{int c=cs[j];add([&](int x){return !(x&c);});}vector<bool> fr(1<<n);for(int d:freeap)fr[d]=true;qm.resize(N);need.assign(n,0);have.assign(n,0);done.assign(req.size(),0);for(int i=0;i<N;i++)qm[i]=fr[a[i]]?(1<<n)-1:((1<<n)-1)^a[i];qual.assign(n,{});for(int m=0;m<n;m++){for(int i=0;i<N;i++)if(qm[i]>>m&1)qual[m].set(i);int s=0;for(int d:freeap)s+=(d>>m)&1;need[m]=T-(1+n*(n-1)/2+min(m,n-1-m)/2)+s;}}
void dynsetup(){aps.clear();apidx.assign(1<<n,-1);for(int x=1;x<(1<<n);x++)if(ap[x]){apidx[x]=aps.size();aps.push_back(x);}if(aps.size()>512)throw runtime_error("AP overflow");base.reset();for(int x:freeap)base.set(apidx[x]);through.assign(n,{});for(int j=0;j<(int)aps.size();j++)for(int m=0;m<n;m++)if(aps[j]>>m&1)through[m].set(j);sub.assign(N,{});apos.assign(aps.size(),-1);avoid.assign(n,{});non.assign(n,0);dyreq.assign(aps.size(),{});dyhave.assign(aps.size(),0);for(int j=0;j<(int)aps.size();j++)for(int v=0;v<N;v++)if(a[v]==aps[j]||!(a[v]&aps[j]))dyreq[j].set(v);for(int i=0;i<N;i++){int x=a[i];if(ap[x])apos[apidx[x]]=i;for(int j=0;j<(int)aps.size();j++)if((x&aps[j])==aps[j])sub[i].set(j);for(int m=0;m<n;m++)if(!(x>>m&1))avoid[m].set(i);}}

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
   for(int v=R._Find_first();v<L;v=R._Find_next(v)){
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
   for(int u=R._Find_first();u<L;u=R._Find_next(u)){
    B Nu=adj[u];Nu.set(u);B candidates=S&Nu;
    for(int v=candidates._Find_first();v<L;v=candidates._Find_next(v)){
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
   for(int u=cls[e]._Find_first();u<L;u=cls[e]._Find_next(u)){
    B neighbors=adj[u]&cls[i];
    if(neighbors.count()>1){valid=false;break;}
    int v=neighbors._Find_first();if(v<L)joint|=adj[u]&adj[v];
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

struct RankHit{B hit;vector<int> edges;};
RankHit rank_hit(B V,B H,int best){
 int m=rankcols.size(), need=rankdef+1; vector<int> parent(m);iota(parent.begin(),parent.end(),0);
 auto root=[&](int i){while(parent[i]!=i)i=parent[i];return i;};
 vector<B> cur(m),past(m); for(int i=0;i<m;i++){cur[i]=rankcols[i]&V;past[i]=rankcols[i]&H;}
 RankHit result; unordered_map<B,int> signatures;
 for(int i=0;i<m;i++){B sig=cur[i]|past[i];auto [it,ins]=signatures.emplace(sig,i);if(!ins){int j=it->second;parent[i]=root(j);result.edges.push_back(j*256+i);if((int)result.edges.size()==need)return result;}}
 // Prefer a cheap separating witness set.  Skip pair-pair tests except at low depth or for nearly saturated nodes.
 vector<pair<int,int>> options; bool allpairs=V.count()<180&&rankdef==0;
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(root(i)!=root(j)&&past[i]==past[j]&&(i<2||j>=107||allpairs)){int w=(cur[i]^cur[j]).count();if(w<best)options.emplace_back(w,i*256+j);}
 sort(options.begin(),options.end());
 for(auto [w,e]:options){int i=e/256,j=e%256; if(root(i)==root(j))continue; B next=result.hit|(cur[i]^cur[j]);if((int)next.count()>=best)continue;parent[root(j)]=root(i);result.hit=next;result.edges.push_back(e);if((int)result.edges.size()==need)return result;}
 result.edges.clear();result.hit.reset();return result;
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

vector<int> sw;
bool dfs(B V,B X,int h,D covered,B H){if(++nodes>cap){capped=true;return false;}int left=T-h; if(h==0)spectral_root(V,X,req,rankbase,a,adj,sw); propagate(V,X,H,req,adj,N); vector<int> budget(n),def(n);vector<D> eligibleAP=through;B freev;for(int j=covered._Find_first();j<512;j=covered._Find_next(j))if(apos[j]>=0)freev.set(apos[j]);for(int m=0;m<n;m++){budget[m]=1+n*(n-1)/2+min(m,n-1-m)/2-(int)(covered&through[m]).count()-non[m];for(int v=H._Find_first();v<L;v=H._Find_next(v))if(!(a[v]>>m&1)){
   int q=a[v];D allowed=through[m];
   for(int j=allowed._Find_first();j<512;j=allowed._Find_next(j))if(!(aps[j]&q))allowed.reset(j);
   int b=avoider_capacity(n,m,q)-(int)(covered&allowed).count()-non[m];
   if(b<budget[m]){budget[m]=b;eligibleAP[m]=allowed;}
  }if(budget[m]<0){emit('K',m);return true;}def[m]=max(0,left-budget[m]);qual[m]=avoid[m]|freev;}for(int m=0;m<n;m++)if(budget[m]==0){B removed=V&~qual[m];V&=qual[m];X|=removed;} // extra marginal cost filtering for small budgets
for(int m=0;m<n;m++){B z=V&~avoid[m];D unseen=eligibleAP[m]&~covered;for(int v=z._Find_first();v<L;v=z._Find_next(v)){int cost=(sub[v]&unseen).count()+ww[a[v]][m];if(cost>budget[m]){V.reset(v);X.set(v);}}}array<R128,16> occupied{},available{};
 for(int j=covered._Find_first();j<512;j=covered._Find_next(j))for(int m=0;m<n;m++)occupied[m]|=resources[aps[j]][m];
 for(int v=H._Find_first();v<L;v=H._Find_next(v))if(!ap[a[v]])for(int m=0;m<n;m++)occupied[m]|=resources[a[v]][m];
 for(int v=V._Find_first();v<L;v=V._Find_next(v))for(int m=0;m<n;m++)available[m]|=resources[a[v]][m];
 for(int m=0;m<n;m++){budget[m]=min(budget[m],rcount(available[m]&~occupied[m]));def[m]=max(0,left-budget[m]);}
 if((int)V.count()<left){emit('S');return true;}if(left<=0)return false;if(spectral_close(V,H,rankbase,a,adj,sw,ap)){emit('F');return true;}B hit;int best=N+1;char why='B';int arg=0;for(int j=0;j<(int)req.size();j++)if(!done[j]){B b=V&req[j];int k=b.count();if(!k){emit('R',j);return true;}if(k<best){hit=b;best=k;why='r';arg=j;}}D extra=covered&~base;for(int j=extra._Find_first();j<512;j=extra._Find_next(j))if(!(H&dyreq[j]).any()){B z=V&dyreq[j];int k=z.count();if(!k){emit('D',j);return true;}if(k<best){best=k;hit=z;why='d';arg=j;}}B piv=V|X;int trials=0;for(int u=piv._Find_first();u<L&&trials<40;u=piv._Find_next(u),trials++){B z=V&~adj[u];int k=z.count();if(k<best){if(k==0){emit('P',u);return true;}best=k;hit=z;why='p';arg=u;}}rebuild_rank(rankcols,rankbase,exceptions,V|H,rankdef);if(rankdef<0){emit('Y');return true;}RankHit rh=rank_hit(V,H,best);if(!rh.edges.empty()){if(rh.hit.none()){emit('Z',rh.edges.size());for(int e:rh.edges)emit('e',e);return true;}if((int)rh.hit.count()<best){hit=rh.hit;best=hit.count();why='z';arg=rh.edges.size();}}vector<vector<int>> cls;vector<int> cm;int cnt[16]={},sum=0;B rem=V;while(rem.any()){B avail=rem;vector<int> c;int mask=0,mx=0;while(avail.any()){int v=avail._Find_first();c.push_back(v);int q=freev[v]?(1<<n)-1:((1<<n)-1)^a[v];mask|=q;mx=max(mx,pc(q));rem.reset(v);avail.reset(v);avail&=~adj[v];}cls.push_back(move(c));cm.push_back(mask);sum+=mx;for(int m=0;m<n;m++)cnt[m]+=(mask>>m)&1;}if((int)cls.size()<left){emit('C');return true;}if((int)cls.size()-left<=2){vector<B> cb;for(auto& c:cls){B z;for(int v:c)z.set(v);cb.push_back(z);}if(infra_bound(cb,adj,(int)cb.size()-left)<left){emit('I');return true;}}auto sumcost=[&](int mask){vector<int> costs;int total=0;for(int m=0;m<n;m++)if(mask>>m&1)total+=budget[m];
 for(auto& cl:cls){int bestcost=100000;for(int v:cl){int cost=0;for(int m=0;m<n;m++)if(mask>>m&1)cost+=ap[a[v]]?(!freev[v]&&bool(a[v]>>m&1)):ww[a[v]][m];bestcost=min(bestcost,cost);}costs.push_back(bestcost);}if((int)costs.size()<left)return true;sort(costs.begin(),costs.end());return accumulate(costs.begin(),costs.begin()+left,0)>total;};
 vector<pair<int,int>> low;for(int m=0;m<n;m++)low.emplace_back(budget[m],m);sort(low.begin(),low.end());int mm=0;for(int i=0;i<n;i++){mm|=1<<low[i].second;if((i==1||i==3||i==7||i==n-1)&&sumcost(mm)){emit('J',mm);return true;}}auto colorcount=[&](B rem){int c=0;while(rem.any()){B avail=rem;c++;while(avail.any()){int v=avail._Find_first();rem.reset(v);avail.reset(v);avail&=~adj[v];}}return c;};
vector<pair<int,int>> pri;for(int m=0;m<n;m++)if(budget[m]>0 && budget[m]<left)pri.emplace_back(cnt[m]+budget[m]-left,m);sort(pri.begin(),pri.end());for(int i=0;i<(int)pri.size()&&i<3;i++){int m=pri[i].second;if(pri[i].first<=6 && colorcount(V&qual[m])+budget[m]<left){emit('W',1<<m);return true;}}for(int i=0;i<(int)pri.size()&&i<3;i++)for(int j=i+1;j<(int)pri.size()&&j<3;j++){int m=pri[i].second,k=pri[j].second;int b=budget[m]+budget[k];if(b<left&&colorcount(V&qual[m]&qual[k])+b<left){emit('W',(1<<m)|(1<<k));return true;}}
int tot=0;for(int m=0;m<n;m++){int d=def[m];if(cnt[m]<d){emit('Q',m);return true;}tot+=max(0,d);if(d<=0)continue;vector<pair<int,int>> sz;for(int j=0;j<(int)cls.size();j++)if(cm[j]>>m&1){int k=0;for(int v:cls[j])k+=qual[m][v];sz.emplace_back(k,j);}sort(sz.begin(),sz.end());int r=cnt[m]-d+1,k=0;for(int j=0;j<r;j++)k+=sz[j].first;if(k<best){best=k;why='q';arg=m;hit.reset();for(int j=0;j<r;j++)for(int v:cls[sz[j].second])if(qual[m][v])hit.set(v);}}if(sum<tot){emit('U');return true;}vector<int> order;bool use=best<=max(12,(int)V.count()/3);emit(use?why:'B',use?arg:0);if(use&&why=='z')for(int e:rh.edges)emit('e',e);for(int j=(int)cls.size()-1;j>=0;j--){if(!use&&j+1<left)break;for(int v:cls[j])if(!use||hit[v])order.push_back(v);}for(int v:order){if(!V[v])continue;if(!ap[a[v]])for(int m=0;m<n;m++)non[m]+=ww[a[v]][m];for(int j=0;j<(int)req.size();j++)done[j]+=req[j][v];bool ok=dfs(V&adj[v],X&adj[v],h+1,covered|sub[v],H|B{}.set(v));if(!ap[a[v]])for(int m=0;m<n;m++)non[m]-=ww[a[v]][m];for(int j=0;j<(int)req.size();j++)done[j]-=req[j][v];if(!ok)return false;V.reset(v);X.set(v);}return true;}
int main(int argc,char**argv){n=atoi(argv[1]);T=1+n*(n-1)/2+4;cap=atoll(argv[2]);ap.assign(1<<n,false);for(int i=0;i<n;i++){ap[1<<i]=true;for(int d=1;i+d<n;d++){int x=1<<i;for(int j=i+d;j<n;j+=d){x|=1<<j;ap[x]=true;}}}sw=make_kernel_weights(n,ap,false);ww=witness_weights(n,ap);resources=make_resources(n,ap);for(int x=1;x<(1<<n);x++)if(ap[x]&&pc(x)==7)cores.push_back(x);for(int i=3;i<argc;i++){string s=argv[i];int mask=stoi(s),pat=-1;auto p=s.find(':');if(p==string::npos)throw runtime_error("expected yes:no");int forbidden=stoi(s.substr(p+1));if((mask&forbidden)||pc(mask)<4||((mask|forbidden)>=(1<<(int)cores.size())))throw runtime_error("invalid partial pattern");setup(mask,forbidden,pat);B V;for(int j=0;j<N;j++)V.set(j);dynsetup();nodes=0;capped=false;proof.clear(); B pv=V,px;propagate(pv,px,B{},req,adj,N); cerr<<s<<",root,"<<N<<","<<pv.count()<<endl;bool ok=dfs(V,B{},0,base,B{});if(ok){ofstream f((string(getenv("CERT_DIR")?getenv("CERT_DIR"):"core_certificates")+"/"+s+".txt"));f<<n<<" "<<mask<<" 22 "<<pat<<" "<<forbidden<<"\n";for(int v:a)f<<v<<" ";f<<"\n";for(auto [c,x]:proof)f<<c<<" "<<x<<"\n";}cout<<s<<","<<N<<","<<nodes<<","<<(ok?"excluded":capped?"cap":"unresolved")<<endl;}}
