#define main archived_main
#include "../round15/generator.laplacian.cpp"
#undef main

using Terms = vector<pair<int,int>>;
using Wide = __int128_t;

struct Direction {
  Terms cols;
  vector<int> eval;
  B support;
  int norm, ordinary, packed;
  bool rectangle;
};

void initialize() {
  n=15; T=110; ap.assign(1<<n,false);
  for(int i=0;i<n;i++) {
    ap[1<<i]=true;
    for(int d=1;i+d<n;d++) {
      int a=1<<i;
      for(int j=i+d;j<n;j+=d) { a|=1<<j; ap[a]=true; }
    }
  }
  sw=make_kernel_weights(n,ap,false);
  ww=witness_weights(n,ap);
  resources=make_resources(n,ap);
  for(int x=1;x<(1<<n);x++) if(ap[x]&&pc(x)==7) cores.push_back(x);
}

int outside_mask(int core,int a,vector<int> const& extensions) {
  int union_ap=core;
  for(int p:extensions) if((a&p)==p) union_ap|=p;
  int answer=0,index=0;
  for(int i=0;i<n;i++) if(!(core>>i&1)) {
    if((a&~union_ap)>>i&1) answer|=1<<index;
    index++;
  }
  return answer;
}

int color_bound(B support,vector<int> const& w) {
  int answer=0;
  for(auto const& group:weighted_classes(support,a,adj,w)) answer+=w[a[group.front()]];
  return answer;
}

int packing_bound(B support,vector<int> const& w,vector<int> const& priv,
                  array<int,256>* table=nullptr) {
  array<int,256> best{},dp{};
  vector<int> items;
  int empty=0;
  for(int v=support._Find_first();v<L;v=support._Find_next(v)) {
    int m=priv[v], weight=w[a[v]];
    if(m==0) { empty+=weight; continue; }
    if(!best[m]) items.push_back(m);
    best[m]=max(best[m],weight);
  }
  for(int room=1;room<256;room++) {
    int first=room&-room;
    dp[room]=dp[room^first];
    for(int m:items) if((m&first) && (m&room)==m)
      dp[room]=max(dp[room],best[m]+dp[room^m]);
  }
  if(table) *table=dp;
  return empty+dp.back();
}

int hybrid_bound(B support,vector<int> const& w,vector<vector<int>> const& priv,int cap,
                 bool useDP,int* best_core=nullptr) {
  if(!useDP) return cap;
  for(size_t j=0;j<priv.size();j++) {
    B group=support&rankbase[107+j];
    if(group.none()) continue;
    int in=packing_bound(group,w,priv[j]);
    if(in>=cap) continue;
    int bound=in+color_bound(support&~group,w);
    if(bound<cap) {
      cap=bound;
      if(best_core) *best_core=j;
    }
  }
  return cap;
}

int scalar(Terms const& u,Terms const& v) {
  int s=0;
  for(auto [i,w]:u) for(auto [j,z]:v) if(i==j) s+=w*z;
  return s;
}

bool minor3(int a,int b,int c,int p,int q,int r) {
  Wide det2=Wide(a)*b-Wide(p)*p;
  Wide first=Wide(a)*r+Wide(p)*q;
  return a>0 && det2>0 && first*first<det2*(Wide(a)*c-Wide(q)*q);
}

bool positive_subspace(vector<Direction> dirs,int dimension,vector<vector<int>> const& priv,
                       bool useDP,bool* trace_short=nullptr,vector<Terms>* witness=nullptr) {
  auto gap=[&](Direction const& u){ return SCALE*u.norm-(useDP?u.packed:u.ordinary); };
  erase_if(dirs,[&](Direction const& u){return gap(u)<=0;});
  sort(dirs.begin(),dirs.end(),[&](auto const& u,auto const& v){return gap(u)>gap(v);});
  if((int)dirs.size()<dimension) return false;
  if(dimension==1) {
    if(witness) witness->push_back(dirs.front().cols);
    return true;
  }
  if(dirs.size()>16) dirs.resize(16);
  int k=dirs.size();
  vector<vector<int>> edge(k,vector<int>(k));
  for(int i=0;i<k;i++) for(int j=0;j<i;j++) {
    B shared=dirs[i].support&dirs[j].support;
    vector<int> w(1<<n);
    for(int v=shared._Find_first();v<L;v=shared._Find_next(v))
      w[a[v]]=sw[a[v]]*abs(dirs[i].eval[v]*dirs[j].eval[v]);
    int cap=hybrid_bound(shared,w,priv,color_bound(shared,w),useDP);
    B pos,neg;
    for(int v=shared._Find_first();v<L;v=shared._Find_next(v)) {
      if(dirs[i].eval[v]*dirs[j].eval[v]>0) pos.set(v);
      else neg.set(v);
    }
    int up=hybrid_bound(pos,w,priv,color_bound(pos,w),useDP);
    int down=hybrid_bound(neg,w,priv,color_bound(neg,w),useDP);
    int g=scalar(dirs[i].cols,dirs[j].cols)*SCALE;
    edge[i][j]=edge[j][i]=min(abs(g)+cap,max(abs(g+down),abs(g-up)));
  }
  bool accepted=false;
  for(int m=0;m<(1<<k);m++) {
    if(pc(m)!=dimension) continue;
    vector<int> chosen;
    for(int i=0;i<k;i++) if(m>>i&1) chosen.push_back(i);
    int i=chosen[0],j=chosen[1];
    bool good=false;
    if(dimension==2)
      good=Wide(gap(dirs[i]))*gap(dirs[j])>Wide(edge[i][j])*edge[i][j];
    if(dimension==3) {
      int h=chosen[2];
      good=minor3(gap(dirs[i]),gap(dirs[j]),gap(dirs[h]),edge[i][j],edge[i][h],edge[j][h]);
    }
    if(dimension>3)
      good=all_of(chosen.begin(),chosen.end(),[&](int u){
        int s=0;for(int v:chosen) s+=edge[u][v];
        return gap(dirs[u])>s;
      });
    if(!good) continue;
    if(!accepted && witness) for(int u:chosen) witness->push_back(dirs[u].cols);
    accepted=true;
    if(!trace_short) return true;
    int trace=0;
    bool ortho=true;
    for(int u:chosen) {
      trace+=(12/dirs[u].norm)*gap(dirs[u]);
      for(int v:chosen) if(v!=u && scalar(dirs[u].cols,dirs[v].cols)) ortho=false;
    }
    if(ortho && trace<=12*(dimension-1)*SCALE) {
      *trace_short=true;
      return true;
    }
  }
  return accepted;
}

void probe(int mask,B pool,B H,vector<Terms> const& terms,vector<Terms> const& rectangles,
           vector<vector<int>> const& priv) {
  B ap_pool;
  for(int v=pool._Find_first();v<L;v=pool._Find_next(v)) if(ap[a[v]]) ap_pool.set(v);
  vector<Direction> accepted;
  int eligible=0,rectangle_eligible=0,dp_gain=0,positive_without=0,positive_with=0,rectangle_gain=0;
  auto test=[&](Terms const& u,B rect_support,bool rect){
    if(rect && (rect_support&ap_pool).any()) return;
    Direction dir{u,vector<int>(N),{},scalar(u,u),0,0,rect};
    vector<int> w(1<<n);
    for(int v=pool._Find_first();v<L;v=pool._Find_next(v)) {
      int value=0;
      for(auto [j,c]:u) value+=c*rankbase[j][v];
      if(!value) continue;
      if(ap[a[v]]) return;
      dir.eval[v]=value;dir.support.set(v);w[a[v]]=sw[a[v]]*value*value;
    }
    eligible++;
    if(rect) rectangle_eligible++;
    dir.ordinary=color_bound(dir.support,w);
    int best_core=-1;
    dir.packed=hybrid_bound(dir.support,w,priv,dir.ordinary,true,&best_core);
    static bool saved=false;
    if(const char* path=getenv("RANK_PACKING_EXAMPLE");
       path && !saved && best_core>=0 && H.count()>=4) {
      saved=true;
      B group=dir.support&rankbase[107+best_core];
      array<int,256> table{};
      int charged=packing_bound(group,w,priv[best_core],&table);
      ofstream f(path);
      f<<"{\"mask\":"<<mask<<",\"depth\":"<<H.count()<<",\"core_index\":"<<best_core
       <<",\"ordinary\":"<<dir.ordinary<<",\"hybrid\":"<<dir.packed<<",\"group_bound\":"<<charged
       <<",\"table\":[";
      for(int i=0;i<256;i++) {if(i)f<<",";f<<table[i];}
      f<<"],\"rows\":[";
      bool first=true;
      for(int u=group._Find_first();u<L;u=group._Find_next(u)) {
        if(!first) f<<",";
        first=false;
        f<<"["<<a[u]<<","<<priv[best_core][u]<<","<<w[a[u]]<<"]";
      }
      f<<"]}\n";
    }
    dp_gain+=(dir.packed<dir.ordinary);
    positive_without+=(dir.ordinary<SCALE*dir.norm);
    if(dir.packed<SCALE*dir.norm) {
      positive_with++;
      rectangle_gain+=rect;
      // A sign change of the whole direction is represented only once.
      accepted.push_back(move(dir));
    }
  };
  for(auto const& u:terms) test(u,{},false);
  for(auto const& u:rectangles) {
    B support;
    for(auto [j,c]:u) support^=rankbase[j];
    test(u,support,true);
  }
  int dimension=rankdef+1;
  vector<Terms> witness;
  bool closes_plain=positive_subspace(accepted,dimension,priv,false,nullptr,&witness);
  bool trace_short=false;
  bool closes_dp=positive_subspace(accepted,dimension,priv,true,&trace_short);
  erase_if(accepted,[](Direction const& u){return u.rectangle;});
  bool closes_no_rect=positive_subspace(accepted,dimension,priv,true);
  B remaining=pool&~H;
  int ordinary_colors=H.count();
  while(remaining.any()) {
    B room=remaining;
    ordinary_colors++;
    while(room.any()) {
      int v=room._Find_first();
      room.reset(v); remaining.reset(v); room&=~adj[v];
    }
  }
  unordered_set<B> signatures;
  for(size_t i=1;i<rankbase.size();i++) {
    B values=pool&rankbase[i];
    if(values.any()) signatures.insert(values);
  }
  if(const char* path=getenv("RANK_PROBE_WITNESSES");
     path && closes_plain && ordinary_colors>=110 && signatures.size()>=110) {
    ofstream out(path,ios::app);
    auto masks=[&](B values) {
      out<<"[";
      bool first=true;
      for(int v=values._Find_first();v<L;v=values._Find_next(v)) {
        if(!first) out<<",";
        first=false;out<<a[v];
      }
      out<<"]";
    };
    out<<"{\"mask\":"<<mask<<",\"pool\":";
    masks(pool);
    out<<",\"selected\":";
    masks(H);
    out<<",\"directions\":[";
    bool first=true;
    for(auto const& u:witness) {
      if(!first)out<<",";
      first=false;
      out<<"[";
      bool head=true;
      for(auto [j,c]:u) {
        if(!head)out<<",";
        head=false;out<<"["<<j<<","<<c<<"]";
      }
      out<<"]";
    }
    out<<"]}\n";
  }
  cout<<mask<<","<<rankdef<<","<<H.count()<<","<<pool.count()<<","<<eligible<<","
      <<rectangle_eligible<<","<<dp_gain<<","<<positive_without<<","<<positive_with<<","
      <<rectangle_gain<<","<<closes_plain<<","<<closes_dp<<","<<closes_no_rect<<","<<ordinary_colors<<","<<signatures.size()<<","<<trace_short<<endl;
}

int main(int argc,char** argv) {
  initialize();
  vector<int> pair_index(1<<n,-1);
  int offset=2;
  for(int x=1;x<(1<<n);x++) if(pc(x)==2) pair_index[x]=offset++;
  auto paircol=[&](int x,int y){return pair_index[(1<<x)|(1<<y)];};
  vector<Terms> rectangles;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++) {
    array<int,4> pairs{paircol(i,j),paircol(k,l),paircol(i,k),paircol(j,l)};
    rectangles.push_back({{pairs[0],1},{pairs[1],1},{pairs[2],-1},{pairs[3],-1}});
    rectangles.push_back({{pairs[0],1},{pairs[1],1},{paircol(i,l),-1},{paircol(j,k),-1}});
    rectangles.push_back({{pairs[2],1},{pairs[3],1},{paircol(i,l),-1},{paircol(j,k),-1}});
  }
  bool snapshots=argc>2 && string(argv[1])=="--states";
  for(int arg=snapshots?3:1;arg<argc;arg++) {
    int mask=stoi(argv[arg]);
    setup(mask,4095^mask,-1);
    vector<Terms> terms;
    for(int i=107;i<(int)rankbase.size();i++) {
      terms.push_back({{i,1}});
      for(int j=2;j<i;j++) if(j>=107 || (rankbase[i]&~rankbase[j]).none())
        terms.push_back({{i,1},{j,-1}});
    }
    for(int i=107;i<(int)rankbase.size();i++)for(int j=i+1;j<(int)rankbase.size();j++)
      for(int k=j+1;k<(int)rankbase.size();k++)
        for(int y:{-1,1}) for(int z:{-1,1}) terms.push_back({{i,1},{j,y},{k,z}});
    vector<vector<int>> priv;
    for(size_t i=0;i<cores.size();i++) if(mask>>i&1) {
      int core=cores[i];
      vector<int> extensions;
      for(int x=1;x<(1<<n);x++) if(ap[x]&&(x&core)==core) extensions.push_back(x);
      vector<int> labels(N);
      for(int v=0;v<N;v++) if((a[v]&core)==core) labels[v]=outside_mask(core,a[v],extensions);
      priv.push_back(move(labels));
    }
    if(snapshots) {
      vector<int> index(1<<n,-1);
      for(int v=0;v<N;v++) index[a[v]]=v;
      ifstream input(string(argv[2])+"/"+argv[arg]+".txt");
      int selected,candidates;
      while(input>>selected>>candidates) {
        B pool,H;
        for(int i=0;i<selected+candidates;i++) {
          int x;
          if(!(input>>x) || x<0 || x>=(1<<n) || index[x]<0) return 2;
          pool.set(index[x]);
          if(i<selected) H.set(index[x]);
        }
        probe(mask,pool,H,terms,rectangles,priv);
      }
      continue;
    }
    B base=rankbase[1], X;
    spectral_root(base,X,req,rankbase,a,adj,sw);
    propagate(base,X,{},req,adj,N);
    probe(mask,base,{},terms,rectangles,priv);
    for(int seed=0;seed<3;seed++) {
      B V=base,H,excluded;
      for(int depth=1;depth<=8;depth++) {
        B best=V;
        for(auto const& r:req) if(!(H&r).any() && (V&r).count()<best.count()) best=V&r;
        if(best.none()) break;
        int index=(best.count()-1)*seed/2;
        int v=best._Find_first();
        while(index--) v=best._Find_next(v);
        H.set(v); V&=adj[v];
        propagate(V,excluded,H,req,adj,N);
        if(depth==1||depth==4||depth==8) probe(mask,V|H,H,terms,rectangles,priv);
        if(V.count()+H.count()<110) break;
      }
    }
  }
}
