"""Combine private-point packing with a one-direction rank witness."""

from pathlib import Path
import sys

kind, src, dst = sys.argv[1:]
source = Path(src).read_text()
header = Path(__file__).with_suffix('.hpp').read_text()


def insert(marker, addition, before=False):
    global source
    assert source.count(marker) == 1, marker
    source = source.replace(marker, addition + marker if before else marker + addition)


if kind == 'generator':
    insert('#ifdef GENERATE_RANK_LEAVES', header + '\nPrivatePoints private_points;\n', before=True)
    insert('rank_core_directions.clear();rank_rectangles.clear();',
           '\n  if(rankdef==0) private_points=packing_points(cores,ap);')
    insert('  vector<RankDirection> good;', '\n  vector<RankDirection> near;')
    marker = 'if(rank_direction(trial,V,H,rankbase,a,adj,ap,sw)) good.push_back(move(trial));'
    insert(marker, '''
    else if(dimension==1 && V.count()<=450 && trial.gap>=-SCALE/4) near.push_back(move(trial));
''')
    insert('  if((int)good.size()<dimension) return false;', r'''
  if(good.empty() && dimension==1 && !near.empty()){
    sort(near.begin(),near.end(),[](const auto& u,const auto& v){return u.gap>v.gap;});
    if(near.size()>2) near.resize(2);
    for(auto const& trial:near) for(int k=0;k<(int)cores.size();k++){
      if(!packing_gap(trial.columns,k,V,H,rankbase,a,adj,ap,sw,private_points)) continue;
      emit('G',k);
      emit('t',trial.columns.size());
      for(auto [j,c]:trial.columns) emit('e',j*c);
      return true;
    }
  }
''', before=True)
elif kind == 'verifier':
    insert('struct Checker{', header + '\n', before=True)
    insert('struct Checker{', 'PrivatePoints private_points;')
    insert("if(tag=='M'){", r'''
if(tag=='G'){
  check(j>=0&&j<(int)cores.size()&&rankbase.size()==111);
  if(private_points[0].empty()) private_points=packing_points(cores,ap);
  int num;char token;
  check(bool(in>>token>>num)&&token=='t'&&num>=1&&num<=4);
  RankTerms terms;
  for(int i=0;i<num;i++){
    int x;
    check(bool(in>>token>>x)&&token=='e'&&x!=0&&x>-(int)rankbase.size()&&x<(int)rankbase.size());
    terms.emplace_back(abs(x),x>0?1:-1);
  }
  check(packing_gap(terms,j,V,H,rankbase,a,adj,ap,sw,private_points));
  return;
}
''', before=True)
else:
    sys.exit('Expected generator or verifier')
Path(dst).write_text(source)
