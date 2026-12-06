"""Add explicit frontier states to the mode-22 generator."""

from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
marker = "bool dfs(B V,B X,int h,D covered,B H){if(++nodes>cap){capped=true;return false;}"
assert source.count(marker) == 1
helper = r'''
const char* frontier_dir=nullptr;
int frontier_depth=-1,frontier_count=0;

unsigned long long order_fingerprint(){
  unsigned long long hash=14695981039346656037ull;
  for(int a0:a) hash=(hash^(unsigned)a0)*1099511628211ull;
  return hash;
}

void save_frontier(B V,B X,B H){
  int index=frontier_count++;
  ofstream f(string(frontier_dir)+"/"+to_string(index)+".state");
  f<<order_fingerprint()<<"\n";
  for(B b:{V,X,H}){
    f<<b.count();
    for(int v=b._Find_first();v<L;v=b._Find_next(v)) f<<" "<<v;
    f<<"\n";
  }
  if(!f) throw runtime_error("failed to save frontier");
  emit('?',index);
}

B read_frontier_set(istream& in){
  B b;int count=0;
  if(!(in>>count)||count<0||count>N) throw runtime_error("invalid frontier count");
  for(int j=0;j<count;j++){
    int v=-1;
    if(!(in>>v)||v<0||v>=N||b[v]) throw runtime_error("invalid frontier index");
    b.set(v);
  }
  return b;
}
'''
source = source.replace(marker, helper + marker + r'''
if(frontier_dir && h>0 && h==frontier_depth){
  save_frontier(V,X,H);
  return true;
}
''')
marker = "bool ok=dfs(V,B{},0,base,B{});"
assert source.count(marker) == 1
resume = r'''
frontier_dir=getenv("FRONTIER_DIR");
frontier_depth=frontier_dir && getenv("FRONTIER_DEPTH")?atoi(getenv("FRONTIER_DEPTH")):-1;
frontier_count=0;
B X,H;
D covered=base;
if(const char* task=getenv("RESUME_TASK")){
  ifstream in(task);
  unsigned long long fingerprint=0;
  if(!(in>>fingerprint)||fingerprint!=order_fingerprint())
    throw runtime_error("frontier vertex order changed");
  V=read_frontier_set(in);
  X=read_frontier_set(in);
  H=read_frontier_set(in);
  string trailing;
  if((V&X).any()||(V&H).any()||(X&H).any()||(in>>trailing))
    throw runtime_error("invalid frontier state");
  for(int v=H._Find_first();v<L;v=H._Find_next(v)){
    covered|=sub[v];
    if(!ap[a[v]]) for(int m=0;m<n;m++) non[m]+=ww[a[v]][m];
    for(size_t j=0;j<req.size();j++) done[j]+=req[j][v];
  }
}
bool ok=dfs(V,X,H.count(),covered,H);
'''
source = source.replace(marker, resume)
assert source.count('ok?"excluded":') == 1
source = source.replace('ok?"excluded":','ok?(frontier_count?"frontier":"excluded"):')
Path(sys.argv[2]).write_text(source)
