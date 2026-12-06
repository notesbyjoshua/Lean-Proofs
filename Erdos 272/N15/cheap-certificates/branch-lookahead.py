from pathlib import Path
import sys

source=Path(sys.argv[1]).read_text()
anchor="if(sum<tot){emit('U');return true;}vector<int> order;"
assert source.count(anchor)==1
lookahead=r'''
// Score a handful of valid witness branches by the remaining color classes
// and vertices in their children. Serialization and replay stay unchanged.
if(h<=4 && best<=48 && best>1) {
  vector<B> color_masks;
  for(auto const& c:cls) {
    B members;
    for(int v:c) members.set(v);
    color_masks.push_back(members);
  }
  auto cost=[&](B const& branch) {
    long long value=0;
    B remaining=V;
    for(int j=(int)cls.size()-1;j>=0;j--) for(int v:cls[j]) {
      if(!branch[v]) continue;
      B child=remaining&adj[v];
      int open=0;
      for(auto const& group:color_masks) open+=(child&group).any();
      int slack=max(0,open-left+2);
      value+=1LL+(!slack?0LL:8LL*slack*slack+(long long)child.count());
      remaining.reset(v);
    }
    return value;
  };
  vector<pair<int,int>> short_req;
  int limit=min(48,best+max(3,best/3));
  for(int j=0;j<(int)req.size();j++) if(!done[j]) {
    int k=(V&req[j]).count();
    if(k>0&&k<=limit) short_req.emplace_back(k,j);
  }
  sort(short_req.begin(),short_req.end());
  long long current=cost(hit);
  int compared=0;
  for(auto [k,j]:short_req) {
    B branch=V&req[j];
    if(branch==hit) continue;
    long long estimate=cost(branch);
    if(estimate<current) { current=estimate; hit=branch; best=k; why='r'; arg=j; }
    if(++compared==6) break;
  }
}
vector<int> order;'''
source=source.replace(anchor,"if(sum<tot){emit('U');return true;}"+lookahead)
Path(sys.argv[2]).write_text(source)
