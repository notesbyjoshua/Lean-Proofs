"""Change only the initial candidate permutation in the saturation generator."""

from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
marks = {
    'vector<B> raw_adj(N), seen_colors(N);': '''
const char* variant_env=getenv("ORDER_VARIANT");
int variant=variant_env?atoi(variant_env):0;
if(variant<0||variant>4) throw runtime_error("unknown order variant");
vector<B> raw_adj(N), seen_colors(N);''',
    '  int v=-1;\n  for(int i=0;i<N;i++) if(colors[i]<0 &&\n    (v<0 || make_tuple(sat[i],deg[i],-a[i])>make_tuple(sat[v],deg[v],-a[v]))) v=i;': '''
  auto key=[&](int i){
    return make_tuple(sat[i],variant==3?-deg[i]:deg[i],variant==2?a[i]:-a[i]);
  };
  int v=-1;
  for(int i=0;i<N;i++) if(colors[i]<0 && (v<0 || key(i)>key(v))) v=i;''',
    'a.clear();\nfor(auto const& g:groups) a.insert(a.end(),g.begin(),g.end());': '''
if(variant==1) reverse(groups.begin(),groups.end());
if(variant==4) stable_sort(groups.begin(),groups.end(),[](auto const& u,auto const& v){
  return u.size()>v.size();
});
a.clear();
for(auto const& g:groups) a.insert(a.end(),g.begin(),g.end());''',
}
for before, after in marks.items():
    assert source.count(before) == 1, before
    source = source.replace(before, after)
Path(sys.argv[2]).write_text(source)
