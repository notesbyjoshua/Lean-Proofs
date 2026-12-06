from pathlib import Path
import sys

source=Path(sys.argv[1]).read_text()
start="vector<pair<int,int>> ds;for(int x:a){int d=0;for(int y:a)d+=compat(x,y);ds.emplace_back(-d,x);}sort(ds.begin(),ds.end());for(int i=0;i<N;i++)a[i]=ds[i].second;"
assert source.count(start)==1
ordering=r'''
vector<B> raw_adj(N), seen_colors(N);
for(int i=0;i<N;i++) for(int j=0;j<i;j++) if(compat(a[i],a[j])) {
  raw_adj[i].set(j);
  raw_adj[j].set(i);
}
vector<int> deg(N), sat(N), colors(N,-1);
for(int v=0;v<N;v++) deg[v]=raw_adj[v].count();
vector<vector<int>> groups;
for(int t=0;t<N;t++) {
  int v=-1;
  for(int i=0;i<N;i++) if(colors[i]<0 &&
    (v<0 || make_tuple(sat[i],deg[i],-a[i])>make_tuple(sat[v],deg[v],-a[v]))) v=i;
  int c=0;
  while(seen_colors[v][c]) ++c;
  colors[v]=c;
  if(c==(int)groups.size()) groups.emplace_back();
  groups[c].push_back(a[v]);
  for(int i=raw_adj[v]._Find_first();i<L;i=raw_adj[v]._Find_next(i))
    if(colors[i]<0 && !seen_colors[i][c]) { seen_colors[i].set(c); ++sat[i]; }
}
a.clear();
for(auto const& g:groups) a.insert(a.end(),g.begin(),g.end());
'''
source=source.replace(start,ordering)
Path(sys.argv[2]).write_text(source)
