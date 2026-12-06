"""Add an integer weighted-quota leaf to the mode-22 experiment."""

from pathlib import Path
import sys

kind, src, dst = sys.argv[1:]
source = Path(src).read_text()
if kind == 'generator':
    marker = 'if(sum<tot){emit(\'U\');return true;}'
    leaf = r'''
if((int)cls.size()-left<=6 && V.count()<=700){
  vector<pair<int,int>> active;
  for(int m=0;m<n;m++) if(def[m]>0) active.emplace_back(cnt[m]-def[m],m);
  sort(active.begin(),active.end());
  if(active.size()>5) active.resize(5);
  int k=active.size();
  if(k>=2){
    vector<unsigned> forms;
    for(auto const& c:cls){
      unsigned patterns=0;
      // One bit for each of the 2^k qualifying-point profiles in this class.
      for(int v:c){
        unsigned q=0;
        for(int i=0;i<k;i++) q|=unsigned(qual[active[i].second][v])<<i;
        patterns|=1u<<q;
      }
      forms.push_back(patterns);
    }
    sort(forms.begin(),forms.end());
    vector<pair<unsigned,int>> hist;
    for(unsigned f:forms){
      if(hist.empty()||hist.back().first!=f) hist.emplace_back(f,1);
      else ++hist.back().second;
    }
    auto excess=[&](int packed){
      int demand=0;
      array<int,32> gain{};
      for(int i=0;i<k;i++) demand+=(packed>>(2*i)&3)*def[active[i].second];
      for(int p=1;p<(1<<k);p++) gain[p]=gain[p&(p-1)]+(packed>>(2*__builtin_ctz(p))&3);
      for(auto [f,num]:hist){
        int cap=0;
        for(;f;f&=f-1) cap=max(cap,gain[__builtin_ctz(f)]);
        demand-=num*cap;
      }
      return demand;
    };
    int chosen=0;
    for(int count=0;count<6;count++){
      int next=-1,best=INT_MIN;
      for(int i=0;i<k;i++) if((chosen>>(2*i)&3)<3){
        int trial=chosen+(1<<(2*i)), score=excess(trial);
        if(score>best){best=score;next=trial;}
      }
      if(next<0) break;
      chosen=next;
      if(best>0){
        int cert=0;
        for(int i=0;i<k;i++) cert|=(chosen>>(2*i)&3)<<(2*active[i].second);
        emit('L',cert);
        return true;
      }
    }
  }
}
'''
    assert source.count(marker) == 1
    source = source.replace(marker, marker + leaf)
elif kind == 'verifier':
    marker = "if(tag=='Q'){"
    assert source.count(marker) == 1
    helper = r'''
bool weighted_quota(int n,int multipliers,const vector<B>& classes,
                    const vector<B>& qual,const vector<int>& deficit){
  if(multipliers<=0||multipliers>=(1<<(2*n))) return false;
  int demand=0,cap=0;
  for(int m=0;m<n;m++) demand+=(multipliers>>(2*m)&3)*deficit[m];
  for(const B& group:classes){
    int hi=0;
    for(int v=group._Find_first();v<M;v=group._Find_next(v)){
      int score=0;
      for(int m=0;m<n;m++) if(qual[m][v]) score+=(multipliers>>(2*m)&3);
      hi=max(hi,score);
    }
    cap+=hi;
    if(cap>=demand) break;
  }
  return cap<demand;
}
'''
    leaf = "if(tag=='L'){check(weighted_quota(n,j,cls,qual,def));return;}\n"
    assert source.count('struct Checker{') == 1
    source = source.replace('struct Checker{', helper + 'struct Checker{')
    source = source.replace(marker, leaf + marker)
else:
    sys.exit('Expected generator or verifier')
Path(dst).write_text(source)
