from pathlib import Path
import sys

source=Path(sys.argv[1]).read_text()
branch="if(sum<tot){emit('U');return true;}vector<int> order;"
assert source.count(branch)==1
source=source.replace(branch,"if(sum<tot){emit('U');return true;}sample_state(V,H);vector<int> order;")
marker='vector<int> sw;'
assert source.count(marker)==1
code=r'''
void sample_state(B V,B H) {
  static const char* path=getenv("SAMPLE_CONTEXTS");
  static int seen=0,saved=0;
  if(!path || H.count()<4 || saved>=40 || ++seen%19!=1) return;
  ++saved;
  ofstream out(path,ios::app);
  out<<H.count()<<" "<<V.count();
  for(int v=H._Find_first();v<L;v=H._Find_next(v)) out<<" "<<a[v];
  for(int v=V._Find_first();v<L;v=V._Find_next(v)) out<<" "<<a[v];
  out<<"\n";
}
'''
Path(sys.argv[2]).write_text(source.replace(marker,marker+code))
