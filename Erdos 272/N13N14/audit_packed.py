"""Compare generated Lean literals against original certificate data, and audit coverage."""
from pathlib import Path
import csv, json, hashlib, sys
from collections import Counter
ROOT = Path(__file__).resolve().parent
source14 = Path(sys.argv[1]) if len(sys.argv)>1 else ROOT.parent.parent/'erdos272_n14_complete'
source13 = Path(sys.argv[2]) if len(sys.argv)>2 else ROOT.parent.parent/'erdos272_certificate_extension'
rows=list(csv.DictReader((ROOT/'manifest.tsv').open(),delimiter='\t'))
headers={13:[],14:[]}; anchors={13:[],14:[]}; totals=Counter()
assert len(rows)==825 and len({r['module'] for r in rows})==825
for row in rows:
    n=int(row['n']); v=row['version']; name=row['source']
    path=(source14/v/'certificates'/name if n==14 else ROOT/'anchor13'/name if v=='anchor' else source13/'certificates13'/name)
    raw=path.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==row['sha256']
    source=(ROOT/'ErdosReplay'/'Cases'/(row['module']+'.lean')).read_text()
    lines=raw.decode().splitlines(); h=list(map(int,lines[0].split())); pool=list(map(int,lines[1].split()))
    expected=([n]+h if v=='anchor' else [h[0],h[1],str(bool(h[2])).lower(),h[3]])
    spec=next(l for l in source.splitlines() if l.startswith('def spec :')).split(':= ',1)[1]
    assert spec[1:-1].split(',')==list(map(str,expected)),row
    arr=source.split('def pool : Array Nat := #[',1)[1].split(']',1)[0]
    assert ([int(x) for x in arr.split(',')] if arr else [])==pool,row
    packed=source.split('def tree : String := String.join [\n',1)[1].split('\n]',1)[0]
    packed=''.join(json.loads(line.rstrip(',')) for line in packed.splitlines())
    assert len(packed)==4*(len(lines)-2)==4*int(row['nodes'])
    expected_bytes=bytearray()
    for line in lines[2:]:
        tag,j=line.split(); j=int(j)+1
        expected_bytes.extend((ord(tag),33+j%64,33+j//64%64,33+j//4096))
    assert packed.encode('ascii')==expected_bytes,row
    (anchors if v=='anchor' else headers)[n].append(tuple(h))
    totals[n]+=int(row['nodes'])
for n in (13,14):
    cores=sorted({sum(1<<(a+i*d) for i in range(7)) for a in range(n) for d in range(1,n) if a+6*d<n})
    perm=[cores.index(int(f'{s:0{n}b}'[::-1],2)) for s in cores]
    def refl(m):return sum(1<<perm[i] for i in range(len(cores)) if m>>i&1)
    direct={m for _,m,e,p in headers[n] if e==0 and p==-1}
    exact={m for _,m,e,p in headers[n] if e==1 and p==-1}
    split={}
    for _,m,e,p in headers[n]:
        if e and p>=0:split.setdefault(m,set()).add(p)
    exact|={m for m,ps in split.items() if ps==set(range(1<<m.bit_count()))}
    universe={min(m,refl(m)) for m in range(1<<len(cores)) if m.bit_count()>=4}
    for m in universe:
        assert m in exact or any((d&m)==d or (refl(d)&m)==refl(d) for d in direct),(n,m)
    expected={(0,m,d,e) for m in range(n) for e in range(2,n) if 2*e<=m and m+2*e<n for d in range(1,e)}|{(1,a,0,0) for a in range(n-8)}
    assert set(anchors[n])==expected
    print(f'n={n}: {len(headers[n])} core trees, {len(anchors[n])} anchor trees, {len(universe)} covered reflection classes, {totals[n]} nodes; packed data matches originals.')
print('Data audit passed. This is not a Lean build.')
