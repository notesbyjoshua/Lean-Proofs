#define main archived_main
#include "../round15/generator.laplacian.cpp"
#undef main

void init() {
 n=15; T=110; ap.assign(1<<n,false);
 for(int i=0;i<n;i++) {
  ap[1<<i]=true;
  for(int d=1;i+d<n;d++) {
   int x=1<<i;
   for(int j=i+d;j<n;j+=d) { x|=1<<j; ap[x]=true; }
  }
 }
 sw=make_kernel_weights(n,ap,false);
 ww=witness_weights(n,ap);
 resources=make_resources(n,ap);
 for(int x=1;x<(1<<n);x++) if(ap[x]&&pc(x)==7) cores.push_back(x);
}

bool apply_direction(B& V,const vector<int>& z,const vector<B>& closed,int& changed,int mode) {
 int norm=inner_product(z.begin(),z.end(),z.begin(),0), threshold=norm*SCALE;
 B as, ns;
 vector<int> w(1<<n);
 for(int u=V._Find_first();u<L;u=V._Find_next(u)) {
  int dot=0;
  for(int j=0;j<(int)z.size();j++) if(z[j] && rankbase[107+j][u]) dot+=z[j];
  if(!dot) continue;
  if(ap[a[u]]) as.set(u);
  else { ns.set(u); w[a[u]]=sw[a[u]]*dot*dot; }
 }
 B cover;
 for(int u=as._Find_first();u<L;u=as._Find_next(u)) cover|=closed[u];
 B target=V&~cover;
 if(target.none()) return false;

 vector<vector<int>> cls;
 if(mode==0) cls=weighted_classes(ns,a,adj,w);
 else {
  vector<int> ids;
  vector<int> degree(N);
  for(int u=ns._Find_first();u<L;u=ns._Find_next(u)) {
   ids.push_back(u);
   degree[u]=(ns&adj[u]).count();
  }
  sort(ids.begin(),ids.end(),[&](int u,int v){
   if(mode==1) return make_tuple(w[a[u]],degree[u],-a[u])>make_tuple(w[a[v]],degree[v],-a[v]);
   if(mode==2) return make_tuple(degree[u],w[a[u]],-a[u])>make_tuple(degree[v],w[a[v]],-a[v]);
   return make_tuple(degree[u],w[a[u]],a[u])>make_tuple(degree[v],w[a[v]],a[v]);
  });
  vector<B> sets;
  for(int u:ids) {
   size_t e=0;
   while(e<sets.size() && (sets[e]&adj[u]).any()) ++e;
   if(e==sets.size()) { sets.emplace_back(); cls.emplace_back(); }
   sets[e].set(u);
   cls[e].push_back(u);
  }
  for(auto& c:cls) sort(c.begin(),c.end(),[&](int u,int v){return w[a[u]]>w[a[v]];});
 }
 B gone;
 for(int v=target._Find_first();v<L;v=target._Find_next(v)) {
  int bound=0;
  for(auto& cl:cls) {
   for(int u:cl) if(closed[v][u]) { bound+=w[a[u]]; break; }
   if(bound>=threshold) break;
  }
  if(bound<threshold) gone.set(v);
 }
 changed+=gone.count();
 V&=~gone;
 return gone.any();
}

int triple_filter(B& live,vector<B> const& closed) {
 int initial=live.count();
 for(int pass=0;pass<3 && live.any();pass++) {
  int before=live.count();
  vector<pair<int,int>> small;
  for(int i=0;i<(int)req.size();i++) {
   int k=(live&req[i]).count();
   if(!k) { live.reset(); return initial; }
   if(k<=60) small.emplace_back(k,i);
  }
  sort(small.begin(),small.end());
  if(small.size()>18) small.resize(18);
  for(int i=0;i<(int)small.size();i++) for(int j=i+1;j<(int)small.size();j++)
   for(int k=j+1;k<(int)small.size();k++) {
    B R=live&req[small[i].second],S=live&req[small[j].second],T=live&req[small[k].second], support;
    if(R.count()*S.count()*T.count()>12000) continue;
    for(int u=R._Find_first();u<L;u=R._Find_next(u)) {
     B valid=S&closed[u];
     for(int v=valid._Find_first();v<L;v=valid._Find_next(v)) {
      B shared=closed[u]&closed[v], tail=T&shared;
      for(int w=tail._Find_first();w<L;w=tail._Find_next(w)) {
       support|=shared&closed[w];
       if((live&~support).none())break;
      }
      if((live&~support).none())break;
     }
     if((live&~support).none())break;
    }
    live&=support;
    if(live.none()) return initial;
   }
  if((int)live.count()==before) break;
 }
 return initial-live.count();
}

int main(int argc,char** argv) {
 if(argc<3) return 2;
 string mode=argv[1];
 if(mode!="contrasts" && mode!="multiple" && mode!="triple" && mode!="dump") return 2;
 if(mode=="dump" && !getenv("ROOT_DATA")) return 2;
 init();
 for(int i=2;i<argc;i++) {
  int mask=stoi(argv[i]);
  setup(mask,4095^mask,-1);
  if(mode=="dump") {
  B V=rankbase[1],X;
  propagate(V,X,{},req,adj,N);
  ofstream out(string(getenv("ROOT_DATA"))+"/"+argv[i]+".txt");
  out<<V.count()<<" "<<req.size()<<" "<<N<<" "<<rankdef<<"\n";
  for(int v=V._Find_first();v<L;v=V._Find_next(v)) {
   int x=a[v];
   out<<x<<" "<<v;
   for(int m=0;m<n;m++) {
    auto r=resources[x][m];out<<" "<<(unsigned long long)r<<" "<<(unsigned long long)(r>>64);
   }
   out<<"\n";
  }
  for(B b:req) {
   b&=V;
   bool first=true;
   for(int v=b._Find_first();v<L;v=b._Find_next(v)) {if(!first)out<<" "; first=false;out<<v;}
   out<<"\n";
  }
   continue;
  }
  if(mode=="triple") {
   B V=rankbase[1],X;
   vector<B> closed=adj;
   for(int v=0;v<N;v++) closed[v].set(v);
   spectral_root(V,X,req,rankbase,a,adj,sw);
   propagate(V,X,{},req,adj,N);
   int old=V.count();
   int removed=triple_filter(V,closed);
   cout<<mask<<","<<old<<","<<V.count()<<","<<removed<<endl;
   continue;
  }
  if(rankdef!=0) return 2;
  int limit=mode=="multiple"?4:1;
  B V,X;
  V=rankbase[1];
  vector<B> closed=adj;
  for(int v=0;v<N;v++) closed[v].set(v);
  propagate(V,X,{},req,adj,N);
  int elementary=V.count(), spectral=0, total=0, size=rankbase.size()-107;
  vector<vector<int>> dirs;
  for(int code=1;code<(int)pow(3,size);code++) {
   vector<int> z(size);
   int v=code, first=0;
   for(int j=0;j<size;j++,v/=3) {
    z[j]=(v%3==2)?-1:v%3;
    if(!first && z[j]) first=z[j];
   }
   if(first>0) dirs.push_back(z);
  }
  stable_sort(dirs.begin(),dirs.end(),[](auto& u,auto& v){
   return inner_product(u.begin(),u.end(),u.begin(),0)<inner_product(v.begin(),v.end(),v.begin(),0);
  });
  spectral_root(V,X,req,rankbase,a,adj,sw);
  propagate(V,X,{},req,adj,N);
  spectral=V.count();
  for(int round=0;round<4;round++) {
   int prev=V.count();
   for(auto& z:dirs) for(int mode=0;mode<limit && V.any();mode++) apply_direction(V,z,closed,total,mode);
   propagate(V,X,{},req,adj,N);
   if(V.none() || (int)V.count()==prev) break;
  }

  cout<<mask<<","<<N<<","<<elementary<<","<<spectral<<","<<V.count()<<","<<total<<endl;
 }
}
