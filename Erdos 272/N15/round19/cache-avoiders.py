"""Precompute the two quantities that depend only on a selected avoider."""

from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
marker = 'vector<int> sw;'
assert source.count(marker) == 1
cache = r'''
vector<array<D,16>> allowed_through;
vector<array<int,16>> fixed_avoider_cap;
void cache_avoiders(){
  allowed_through.resize(N);
  fixed_avoider_cap.resize(N);
  for(int v=0;v<N;v++) for(int m=0;m<n;m++) if(!(a[v]>>m&1)){
    D allowed=through[m];
    for(int j=allowed._Find_first();j<512;j=allowed._Find_next(j))
      if(!(aps[j]&a[v])) allowed.reset(j);
    allowed_through[v][m]=allowed;
    fixed_avoider_cap[v][m]=avoider_capacity(n,m,a[v]);
  }
}
'''
start = source.index('   int q=a[v];D allowed=through[m];')
end = source.index('-(int)(covered&allowed).count()-non[m];',start)
source = source[:start] + '''   const D& allowed=allowed_through[v][m];
   int b=fixed_avoider_cap[v][m]''' + source[end:]
if 'struct Checker{' in source:
    marker_call = 'D covered=base;'
    assert source.count(marker_call) == 1
    source = source.replace(marker_call, 'if(allowed_through.empty())cache_avoiders();'+marker_call)
else:
    marker_call = 'dynsetup();nodes=0'
    assert source.count(marker_call) == 1
    source = source.replace(marker_call, 'dynsetup();cache_avoiders();nodes=0')
Path(sys.argv[2]).write_text(source.replace(marker,marker+cache))
