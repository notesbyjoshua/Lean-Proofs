"""Pack original compact trees into Lean source; no result is inferred from hashes."""
import csv, hashlib, json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
COMPLETE = Path(sys.argv[1]) if len(sys.argv)>1 else ROOT.parent.parent/'erdos272_n14_complete'
EXT = Path(sys.argv[2]) if len(sys.argv)>2 else ROOT.parent.parent/'erdos272_certificate_extension'
VERSIONS = {'base':0,'v1':0,'v2':1,'dynamic':2,'dynamic2':3,'repair':4}
DEST = ROOT/'ErdosReplay'/'Cases'
DEST.mkdir(parents=True,exist_ok=True)

def read_tree(p):
    with p.open() as f:
        header = tuple(map(int,f.readline().split()))
        pool = list(map(int,f.readline().split()))
        buf=bytearray()
        for line in f:
            tag,j=line.split(); j=int(j)+1
            assert len(tag)==1 and 0<=j<64**3
            buf.extend((ord(tag),33+j%64,33+(j//64)%64,33+j//4096))
    packed=buf.decode('ascii')
    assert len(packed)%4==0
    return header,pool,packed

def lean_arr(xs):
    return '#['+','.join(map(str,xs))+']'

def literal(s):
    # All payload bytes are printable ASCII; JSON and Lean use the same two
    # escapes needed here (quote and backslash).
    return json.dumps(s,ensure_ascii=True)

rows=[]; modules=[]; core=[]; anchor=[]
records={(r['version'],r['certificate']):r for r in csv.DictReader((COMPLETE/'verified.tsv').open(),delimiter='\t')}
inputs=[]
for version in [*VERSIONS,'anchor']:
    for p in sorted((COMPLETE/version/'certificates').glob('*.txt')):
        inputs.append((14,version,p))
for p in sorted((EXT/'certificates13').glob('*.txt')): inputs.append((13,'base',p))
for p in sorted((ROOT/'anchor13').glob('*.txt')): inputs.append((13,'anchor',p))
for i,(n,version,p) in enumerate(inputs):
    h,pool,tree=read_tree(p); nodes=len(tree)//4
    digest=hashlib.sha256(p.read_bytes()).hexdigest()
    if n==14:
        old=records[(version,p.name)]
        assert int(old['nodes'])==nodes and old['sha256']==digest
    name=f'Case{i:04d}'
    module='ErdosReplay.Cases.'+name
    modules.append(module)
    if version=='anchor':
        kind,m,d,e=h
        spec=f'⟨{n},{kind},{m},{d},{e}⟩'
        specType='AnchorSpec'; checker='acceptsAnchor spec pool tree'; anchor.append(name)
    else:
        hn,m,ex,pat=h; assert hn==n
        spec=f'⟨{n},{m},{str(bool(ex)).lower()},{pat}⟩'
        specType='CoreSpec'; checker=f'acceptsCore {VERSIONS[version]} spec pool tree'; core.append(name)
    # Keep the native compiler's maximum literal size manageable by concatenating chunks.
    chunks=[tree[j:j+65536] for j in range(0,len(tree),65536)]
    code=f'''import ErdosReplay.Checker\n\nnamespace ErdosReplay.{name}\n\ndef spec : {specType} := {spec}\ndef pool : Array Nat := {lean_arr(pool)}\ndef tree : String := String.join [\n'''+',\n'.join(map(literal,chunks))+f'''\n]\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem accepted : {checker} {nodes} = true := by\n  native_decide\n\nend ErdosReplay.{name}\n'''
    (DEST/(name+'.lean')).write_text(code)
    rows.append((name,n,version,p.name,nodes,digest))
assert len([r for r in rows if r[1]==14])==722
assert len(core)==706+91
assert len(anchor)==16+12
with (ROOT/'manifest.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','n','version','source','nodes','sha256']);w.writerows(rows)
coverage='import ErdosReplay.Finite\n'+'\n'.join('import '+m for m in modules)+'\n\nnamespace ErdosReplay\n'
coverage+='def coreHeaders : Array CoreSpec := #[\n'+',\n'.join(x+'.spec' for x in core)+'\n]\n'
coverage+='def anchorHeaders : Array AnchorSpec := #[\n'+',\n'.join(x+'.spec' for x in anchor)+'\n]\n'
for n in (13,14):
    coverage+=f'\nset_option maxHeartbeats 0 in\ntheorem coreCoverage{n} : covers {n} coreHeaders = true := by native_decide\n'
    coverage+=f'\nset_option maxHeartbeats 0 in\ntheorem anchorCoverage{n} : coversAnchors {n} anchorHeaders = true := by native_decide\n'
coverage+='\nend ErdosReplay\n'
(ROOT/'ErdosReplay'/'Coverage.lean').write_text(coverage)
star='import ErdosReplay.Finite\n\nnamespace ErdosReplay\n'
for n in (13,14):
    partitions=json.loads((ROOT/'Star'/f'star{n}.json').read_text()); assert len(partitions)==n
    for m,classes in enumerate(partitions):
        # Verify partitions with independent direct Python enumeration before packing.
        def ap(s):
            xs=[i for i in range(n) if s>>i&1]
            return bool(xs) and (len(xs)<=2 or all(b-a==xs[1]-xs[0] for a,b in zip(xs,xs[1:])))
        table=[ap(s) for s in range(1<<n)]
        assert sorted(x for cl in classes for x in cl)==[x for x in range(1<<n) if x>>m&1]
        assert len(classes)<=1+n*(n-1)//2+min(m,n-1-m)//2
        assert all(not table[a&b] for cl in classes for i,a in enumerate(cl) for b in cl[:i])
        nm=f'star{n}_{m}'
        star+='\ndef '+nm+' : Array (Array Nat) := #[\n'+',\n'.join(lean_arr(cl) for cl in classes)+'\n]\n'
        star+=f'\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem {nm}_accepted : checkStar {n} {m} {nm} = true := by native_decide\n'
star+='\nend ErdosReplay\n'
(ROOT/'ErdosReplay'/'StarData.lean').write_text(star)
(ROOT/'ErdosReplay.lean').write_text('import ErdosReplay.Coverage\nimport ErdosReplay.StarData\n')
print('Packed',len(rows),'trees;',len(core),'core and',len(anchor),'anchor;',sum(r[4] for r in rows),'nodes.')
