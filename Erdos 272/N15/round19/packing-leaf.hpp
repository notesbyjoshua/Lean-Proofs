using PrivatePoints = array<vector<unsigned char>,12>;

PrivatePoints packing_points(const vector<int>& cores,const vector<bool>& ap){
  PrivatePoints result;
  if(cores.size()!=result.size()) throw runtime_error("expected 12 seven-term progressions");
  constexpr int universe=(1<<15)-1;
  for(int k=0;k<(int)cores.size();k++){
    int c=cores[k],outside=universe^c;
    vector<int> ap_points(1<<15);
    for(int p=1;p<=universe;p++) if(ap[p]&&(p&c)==c&&p!=c){
      int remainder=universe^p;
      for(int q=remainder;;q=(q-1)&remainder){
        ap_points[p|q]|=p^c;
        if(!q) break;
      }
    }
    result[k].resize(1<<15);
    for(int q=outside;;q=(q-1)&outside){
      int private_mask=q&~ap_points[q|c],position=0,packed=0;
      for(int points=outside;points;points&=points-1){
        if(private_mask&(points&-points)) packed|=1<<position;
        ++position;
      }
      result[k][q|c]=packed;
      if(!q) break;
    }
  }
  return result;
}

array<int,256> private_packing_table(const array<int,256>& item){
  array<int,256> dp{};
  for(int f=1;f<256;f++) if(item[f])
    for(int used=0;used<256;used++) if(!(used&f)) dp[used|f]=max(dp[used|f],dp[used]+item[f]);
  return dp;
}

bool packing_gap(const RankTerms& terms,int k,B V,B H,const vector<B>& base,
                 const vector<int>& masks,const vector<B>& adj,const vector<bool>& ap,
                 const vector<int>& weight,const PrivatePoints& points){
  if(base.size()!=111 || k<0 || k>=(int)points.size() || points[k].empty() ||
     terms.empty() || terms.size()>4) return false;
  bitset<256> seen;
  B support;
  for(auto [j,c]:terms){
    if(j<=0||j>=(int)base.size()||seen[j]||abs(c)!=1) return false;
    seen.set(j);
    support|=base[j];
  }
  B possible=(V|H)&support,unpacked;
  array<int,256> item{};
  vector<int> weights(1<<15);
  int fixed=0;
  for(int v=possible._Find_first();v<possible.size();v=possible._Find_next(v)){
    int x=0,a=masks[v];
    for(auto [j,c]:terms) x+=c*base[j][v];
    if(!x) continue;
    if(ap[a]) return false;
    int w=weight[a]*x*x;
    if(H[v]) fixed+=w;
    else if(int footprint=points[k][a]) item[footprint]=max(item[footprint],w);
    else {unpacked.set(v);weights[a]=w;}
  }
  if(fixed>=SCALE*(int)terms.size()) return false;
  auto dp=private_packing_table(item);
#ifndef GENERATE_RANK_LEAVES
  for(int f=1;f<256;f++) if(item[f])
    for(int rest=255^f;;rest=(rest-1)&(255^f)){
      if(dp[rest]+item[f]>dp[rest|f]) return false;
      if(!rest) break;
    }
#endif
  long long cap=fixed+dp.back();
  if(cap>=SCALE*(int)terms.size()) return false;
  cap+=rank_weight_cap(unpacked,B{},masks,adj,weights);
  return cap<SCALE*(int)terms.size();
}
