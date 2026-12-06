"""Run the existing independent-color bound before expensive rank tests."""

from pathlib import Path
import sys

src, dst = sys.argv[1:]
source = Path(src).read_text()
if 'struct Checker{' in source:
    start = 'int left=T-H.count();'
    assert source.count(start) == 1
    source = source.replace(start, start + r'''
if(left>0 && tag=='S' && V.count()<(size_t)left) return;
if(left>0 && tag=='C'){
  B rem=V;
  int count=0;
  while(rem.any() && count<left){
    ++count;
    B avail=rem;
    for(int v=avail._Find_first();v<M;v=avail._Find_first()){
      rem.reset(v);
      avail.reset(v);
      avail&=~adj[v];
    }
  }
  if(count<left) return;
}
''')
else:
    begin = 'vector<vector<int>> cls;vector<int> cm;'
    end = "if((int)cls.size()<left){emit('C');return true;}"
    start = 'if(left<=0)return false;'
    assert source.count(begin) == source.count(end) == source.count(start) == 1
    i = source.index(begin)
    j = source.index(end, i) + len(end)
    color = source[i:j]
    source = source[:i] + source[j:]
    source = source.replace(start, start + '\n' + color + '\n')
Path(dst).write_text(source)
