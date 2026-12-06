"""Avoid constructing the unused tail of saturated capacity bounds."""

from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()
marker = 'bool spectral_close('
assert source.count(marker) == 1
source = source.replace(marker, r'''
int capped_weighted_classes(B V,const vector<int>& a,const vector<B>& adj,const vector<int>& w,
                           int limit){
  vector<int> order;
  for(int v=V._Find_first();v<V.size();v=V._Find_next(v)) if(w[a[v]]) order.push_back(v);
  sort(order.begin(),order.end(),[&](int u,int v){
    return make_pair(w[a[u]],-a[u])>make_pair(w[a[v]],-a[v]);
  });
  vector<B> colors;
  int cap=0;
  for(int v:order){
    size_t i=0;
    while(i<colors.size() && (colors[i]&adj[v]).any()) ++i;
    if(i==colors.size()){
      cap+=w[a[v]];
      if(cap>=limit) return limit;
      colors.emplace_back();
    }
    colors[i].set(v);
  }
  return cap;
}
''' + marker)
for pool, limit in [('V&rankbase[i]', 'SCALE'), ('V&s', '2*SCALE')]:
    old = f'for(auto& cl:weighted_classes({pool},a,adj,w)){{cap+=w[a[cl[0]]];if(cap>={limit})break;}}'
    assert source.count(old) == 1
    source = source.replace(old, f'cap+=capped_weighted_classes({pool},a,adj,w,{limit}-cap);')

marker = 'array<R128,16> occupied{},available{};'
assert source.count(marker) == 1
source = source.replace(marker, marker + '\n unsigned active=0;')
old = r' for\(int v=V\._Find_first\(\);v<([LM]);v=V\._Find_next\(v\)\)for\(int m=0;m<n;m\+\+\)available\[m\]\|=resources\[a\[v\]\]\[m\];'
new = r'''
 for(int m=0;m<n;m++) if(budget[m]>0) active|=1u<<m;
 int scanned=0;
 for(int v=V._Find_first();v<\1&&active;v=V._Find_next(v)){
   for(unsigned bits=active;bits;bits&=bits-1){
     int m=__builtin_ctz(bits);
     available[m]|=resources[a[v]][m];
   }
   if((++scanned&31)==0) for(unsigned bits=active;bits;bits&=bits-1){
     int m=__builtin_ctz(bits);
     if(rcount(available[m]&~occupied[m])>=budget[m]) active^=1u<<m;
   }
 }
'''
source, count = re.subn(old, new, source)
assert count == 1
Path(sys.argv[2]).write_text(source)
