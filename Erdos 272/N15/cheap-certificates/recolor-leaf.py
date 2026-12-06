from pathlib import Path
import sys

kind, original, out=sys.argv[1:]
source=Path(original).read_text()
code=r'''
// Every class is independent, regardless of the order chosen by the caller.
int recolor(B live, const vector<B>& adj, int mode) {
  vector<int> order;
  for(int v=live._Find_first();v<live.size();v=live._Find_next(v)) order.push_back(v);
  vector<int> deg(adj.size());
  if(mode==0) reverse(order.begin(),order.end());
  if(mode>0) {
    for(int v:order) deg[v]=(live&adj[v]).count();
    sort(order.begin(),order.end(),[&](int x,int y){
      return mode==1?make_pair(deg[x],-x)>make_pair(deg[y],-y):
                     make_pair(deg[x],x)>make_pair(deg[y],y);
    });
  }
  vector<B> classes;
  for(int v:order) {
    size_t k=0;
    while(k<classes.size() && (classes[k]&adj[v]).any()) ++k;
    if(k==classes.size()) classes.emplace_back();
    classes[k].set(v);
  }
  return classes.size();
}
'''
if kind=='generator':
    key="vector<int> sw;"
    anchor="if(sum<tot){emit('U');return true;}vector<int> order;"
    replacement=r'''
if((int)cls.size()-left<=8 && V.count()<=700) {
  for(int mode=0;mode<3;mode++) if(recolor(V,adj,mode)<left) {
    emit('A',mode);
    return true;
  }
}
vector<int> order;'''
    assert source.count(anchor)==1
    source=source.replace(anchor,"if(sum<tot){emit('U');return true;}"+replacement)
elif kind=='verifier':
    key="struct Checker"
    anchor="check(left>0);if(tag=='F')"
    assert source.count(anchor)==1
    source=source.replace(anchor,"check(left>0);if(tag=='A'){check(j>=0&&j<=2&&recolor(V,adj,j)<left);return;}if(tag=='F')")
else:
    raise ValueError(kind)
assert source.count(key)==1
Path(out).write_text(source.replace(key,code+key))
