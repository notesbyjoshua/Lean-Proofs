"""Try smaller rank-forest branch targets using overlap of separating vertices."""

from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
start = ' sort(options.begin(),options.end());\n for(auto [w,e]:options)'
assert source.count(start) == 1
source = source.replace(start, ''' sort(options.begin(),options.end());
 bool try_overlap=need>1 && best>=4 && best<=48 && !options.empty();
 vector<int> initial_parent;
 RankHit initial;
 if(try_overlap){initial_parent=parent;initial=result;}
 for(auto [w,e]:options)''')
end = ' result.edges.clear();result.hit.reset();return result;'
assert source.count(end) == 1
source = source.replace(end, r'''
 // The verifier still checks the same forest edges and their union of witnesses.
 if(try_overlap){
   int alternatives=min((int)options.size(),40);
   vector<B> witness;
   witness.reserve(alternatives);
   for(int t=0;t<alternatives;t++){
     int e=options[t].second;
     witness.push_back(cur[e/256]^cur[e%256]);
   }
   for(int seed=0;seed<min(alternatives,4);seed++){
     parent=initial_parent;
     result=initial;
     auto add_edge=[&](int t){
       int e=options[t].second;
       parent[root(e%256)]=root(e/256);
       result.edges.push_back(e);
       result.hit|=witness[t];
     };
     add_edge(seed);
     while((int)result.edges.size()<need){
       int next=-1,cap=best;
       for(int t=0;t<alternatives;t++){
         int e=options[t].second;
         if(root(e/256)==root(e%256)) continue;
         int size=(result.hit|witness[t]).count();
         if(size<cap){next=t;cap=size;}
       }
       if(next<0) break;
       add_edge(next);
     }
     if((int)result.edges.size()==need) return result;
   }
 }
''' + end)
Path(sys.argv[2]).write_text(source)
