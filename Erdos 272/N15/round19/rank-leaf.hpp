// The enclosing source supplies B, SCALE, and weighted_classes.
using RankTerms = vector<pair<int,int>>;
using RankWide = __int128_t;

struct RankDirection {
  RankTerms columns;
  B support;
  vector<signed char> values;
  int norm=0;
  long long gap=0;
};

long long rank_weight_cap(B V,B H,const vector<int>& a,const vector<B>& adj,
                          const vector<int>& weights) {
  long long total=0;
  for(int u=H._Find_first();u<H.size();u=H._Find_next(u)) total+=weights[a[u]];
  for(auto const& group:weighted_classes(V,a,adj,weights)) total+=weights[a[group.front()]];
  return total;
}

bool rank_direction(RankDirection& dir,B V,B H,const vector<B>& base,
                    const vector<int>& a,const vector<B>& adj,
                    const vector<bool>& ap,const vector<int>& ginv) {
  dir.values.assign(a.size(),0);
  vector<int> weights(1<<15);
  B pool=V|H;
  B possible=dir.support&pool;
  int end=possible.size();
  for(int v=possible._Find_first();v<end;v=possible._Find_next(v)){
    int x=0;
    for(auto [j,c]:dir.columns) x+=c*base[j][v];
    if(!x) continue;
    if(ap[a[v]]) return false;
    dir.values[v]=x;
    weights[a[v]]=ginv[a[v]]*x*x;
  }
  dir.gap=1LL*SCALE*dir.norm-rank_weight_cap(V&possible,H&possible,a,adj,weights);
  return dir.gap>0;
}

long long rank_cross(const RankDirection& u,const RankDirection& v,B V,B H,
                     const vector<int>& a,const vector<B>& adj,const vector<int>& ginv) {
  long long gram=0;
  for(auto [i,x]:u.columns) for(auto [j,y]:v.columns) if(i==j) gram+=SCALE*x*y;
  vector<int> weights(1<<15);
  B shared=(V|H)&u.support&v.support,pos,neg;
  for(int i=shared._Find_first();i<shared.size();i=shared._Find_next(i)){
    int product=u.values[i]*v.values[i];
    if(!product) continue;
    weights[a[i]]=ginv[a[i]]*abs(product);
    (product>0?pos:neg).set(i);
  }
  long long up=rank_weight_cap(V&pos,H&pos,a,adj,weights);
  long long down=rank_weight_cap(V&neg,H&neg,a,adj,weights);
  return max(abs(gram-up),abs(gram+down));
}

bool rank_two(long long a,long long b,long long p) {
  return a>0 && b>0 && RankWide(a)*b>RankWide(p)*p;
}

bool rank_three(long long a,long long b,long long c,long long p,long long q,long long r) {
  if(!rank_two(a,b,p) || !rank_two(a,c,q) || !rank_two(b,c,r)) return false;
  RankWide v=RankWide(a)*r+RankWide(p)*q;
  return v*v<(RankWide(a)*b-RankWide(p)*p)*(RankWide(a)*c-RankWide(q)*q);
}

bool check_rank_leaf(const vector<RankTerms>& witness,B V,B H,const vector<B>& base,
                     const vector<int>& a,const vector<B>& adj,
                     const vector<bool>& ap,const vector<int>& ginv) {
  int dimension=(int)base.size()-110;
  if(dimension<1 || dimension>3 || (int)witness.size()!=dimension) return false;
  vector<RankDirection> dirs;
  for(auto const& terms:witness){
    if(terms.empty()||terms.size()>4) return false;
    RankDirection dir;
    dir.columns=terms;
    bitset<256> seen;
    for(auto [j,c]:terms){
      if(j<=0||j>=(int)base.size()||j>=256||seen[j]||abs(c)!=1) return false;
      seen.set(j); dir.support|=base[j]; dir.norm++;
    }
    if(!rank_direction(dir,V,H,base,a,adj,ap,ginv)) return false;
    dirs.push_back(move(dir));
  }
  if(dimension==1) return true;
  long long p=rank_cross(dirs[0],dirs[1],V,H,a,adj,ginv);
  if(dimension==2) return rank_two(dirs[0].gap,dirs[1].gap,p);
  long long q=rank_cross(dirs[0],dirs[2],V,H,a,adj,ginv);
  long long r=rank_cross(dirs[1],dirs[2],V,H,a,adj,ginv);
  return rank_three(dirs[0].gap,dirs[1].gap,dirs[2].gap,p,q,r);
}

#ifdef GENERATE_RANK_LEAVES
struct RankProbe {
  RankDirection dir;
  B ap_support;
};
vector<RankProbe> rank_core_directions,rank_rectangles;

void build_rank_probes(){
  rank_core_directions.clear();rank_rectangles.clear();
  if(rankdef<0 || rankdef>2) return;
  B apset;
  for(int i=0;i<N;i++) if(ap[a[i]]) apset.set(i);
  auto add=[&](vector<RankProbe>& list,RankTerms terms,bool rectangle=false){
    RankProbe p;
    p.dir.columns=move(terms);
    for(auto [i,c]:p.dir.columns){
      if(rectangle) p.dir.support^=rankbase[i];
      else p.dir.support|=rankbase[i];
      p.dir.norm++;
    }
    p.ap_support=p.dir.support&apset;
    if(!rectangle && p.dir.columns.size()>1){
      for(int v=p.ap_support._Find_first();v<L;v=p.ap_support._Find_next(v)){
        int x=0;
        for(auto [j,c]:p.dir.columns) x+=c*rankbase[j][v];
        if(!x) p.ap_support.reset(v);
      }
    }
    list.push_back(move(p));
  };
  for(int i=107;i<(int)rankbase.size();i++){
    add(rank_core_directions,{{i,1}});
    for(int j=2;j<i;j++) if(j>=107 || (rankbase[i]&~rankbase[j]).none())
      add(rank_core_directions,{{i,1},{j,-1}});
  }
  int paircol[16][16]{},column=2;
  for(int x=1;x<(1<<n);x++) if(pc(x)==2){
    int i=__builtin_ctz((unsigned)x),j=__builtin_ctz((unsigned)(x^(1<<i)));
    paircol[i][j]=column++;
  }
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++) for(int l=k+1;l<n;l++){
    int a=paircol[i][j],b=paircol[k][l],c=paircol[i][k],d=paircol[j][l];
    int e=paircol[i][l],f=paircol[j][k];
    add(rank_rectangles,{{a,1},{b,1},{c,-1},{d,-1}},true);
    add(rank_rectangles,{{a,1},{b,1},{e,-1},{f,-1}},true);
    add(rank_rectangles,{{c,1},{d,1},{e,-1},{f,-1}},true);
  }
}

bool search_rank_leaf(B V,B H){
  int dimension=rankdef+1;
  if(dimension<1||dimension>3) return false;
  vector<RankDirection> good;
  B pool=V|H;
  auto test=[&](const RankProbe& p){
    if((p.ap_support&pool).any()) return;
    RankDirection trial=p.dir;
    if(rank_direction(trial,V,H,rankbase,a,adj,ap,sw)) good.push_back(move(trial));
  };
  for(auto const& p:rank_core_directions) test(p);
  vector<pair<int,int>> rect;
  if(good.empty()||dimension>1)
    for(int i=0;i<(int)rank_rectangles.size();i++){
      auto const& r=rank_rectangles[i];
      if((r.ap_support&pool).none()) rect.emplace_back((r.dir.support&pool).count(),i);
    }
  sort(rect.begin(),rect.end());
  for(int i=0;i<(int)rect.size()&&i<12;i++) test(rank_rectangles[rect[i].second]);
  if((int)good.size()<dimension) return false;
  sort(good.begin(),good.end(),[](auto const& a,auto const& b){return a.gap>b.gap;});
  if(good.size()>12) good.resize(12);
  auto emit_witness=[&](initializer_list<int> indices){
    emit('M',indices.size());
    for(int i:indices){
      auto const& u=good[i].columns;
      emit('t',u.size());
      for(auto [column,c]:u) emit('e',column*c);
    }
    return true;
  };
  if(dimension==1) return emit_witness({0});
  int n=good.size();
  vector<vector<long long>> cross(n,vector<long long>(n));
  for(int j=0;j<n;j++) for(int i=0;i<j;i++){
    long long e=rank_cross(good[i],good[j],V,H,a,adj,sw);
    if(rank_two(good[i].gap,good[j].gap,e)){
      if(dimension==2) return emit_witness({i,j});
      cross[i][j]=cross[j][i]=e;
    }else cross[i][j]=cross[j][i]=-1;
  }
  if(dimension==3) for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++)
    if(cross[i][j]>=0 && cross[i][k]>=0 && cross[j][k]>=0 &&
       rank_three(good[i].gap,good[j].gap,good[k].gap,cross[i][j],cross[i][k],cross[j][k]))
       return emit_witness({i,j,k});
  return false;
}
#endif
