"""Add checked small-rank leaves to a mode-22 generator or replayer."""

from pathlib import Path
import sys

kind, source_path, output = sys.argv[1:]
source = Path(source_path).read_text()
header = (Path(__file__).resolve().parent / 'rank-leaf.hpp').read_text()
if kind == 'generator':
    key = 'vector<int> sw;'
    tx = '#define GENERATE_RANK_LEAVES\n' + header
    anchor = 'if(sum<tot){emit(\'U\');return true;}'
    assert source.count(anchor) == 1
    cut = """
if(h>=4 && h<=17 && V.count()<=1400 && (int)cls.size()-left<=5
   && search_rank_leaf(V,H)) return true;
"""
    source = source.replace(anchor, anchor+cut)
    key2 = 'dynsetup();'
    assert source.count(key2) == 1
    source = source.replace(key2, key2+'build_rank_probes();')
elif kind == 'verifier':
    key = 'struct Checker'
    tx = header
    anchor = "check(left>0);"
    assert source.count(anchor) == 1
    check = """
if(tag=='M'){
  check(j>=1&&j<=3&&j==(int)rankbase.size()-110);
  vector<RankTerms> dirs;
  for(int k=0;k<j;k++){
    int num;char token;
    check(bool(in>>token>>num)&&token=='t'&&num>=1&&num<=4);
    RankTerms terms;
    for(int l=0;l<num;l++){
      int x;
      check(bool(in>>token>>x)&&token=='e'&&x!=0&&x>-(int)rankbase.size()&&x<(int)rankbase.size());
      terms.emplace_back(abs(x),x>0?1:-1);
    }
    dirs.push_back(move(terms));
  }
  check(check_rank_leaf(dirs,V,H,rankbase,a,adj,ap,sw));
  return;
}
"""
    source = source.replace(anchor, anchor+check)
else:
    raise ValueError(kind)
assert source.count(key) == 1
pos = source.index(key)
if kind == 'generator':
    pos += len(key)
Path(output).write_text(source[:pos]+'\n'+tx+'\n'+source[pos:])
