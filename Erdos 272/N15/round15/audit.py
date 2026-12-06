import json
from collections import Counter
from pathlib import Path
before = set(json.loads(Path('unresolved_before.json').read_text()))
assert len(before) == 532
verified = {}
attempted = set()
for i in range(1, 7):
    folder = f'batch{i}'
    masks = set(json.loads(Path(folder + '.json').read_text()))
    assert masks <= before
    assert all(m.bit_count() in (5, 6) for m in masks)
    attempted.update(masks)
    lines = Path(folder + '_replay.log').read_text().splitlines()
    batch = {}
    for line in lines[:-1]:
        name, count = line.split()
        m = int(name.split(':')[0])
        assert m in masks and m not in verified and m not in batch
        with Path(folder, name + '.txt').open() as f:
            header = list(map(int, f.readline().split()))
        assert header == [15, m, 22, -1, 4095 ^ m]
        batch[m] = int(count)
    assert lines[-1] == f'VERIFIED {len(batch)} certificates, {sum(batch.values())} nodes'
    verified.update(batch)
remaining = before - verified.keys()
Path('verified_new.json').write_text(json.dumps(sorted(verified), indent=2)+'\n')
Path('unresolved.json').write_text(json.dumps(sorted(remaining), indent=2)+'\n')
print('Distinct masks attempted:', len(attempted))
print('Verified new:', len(verified), 'nodes:', sum(verified.values()))
print('By core count:', dict(sorted(Counter(m.bit_count() for m in verified).items())))
print('Remaining:', len(remaining), dict(sorted(Counter(m.bit_count() for m in remaining).items())))
print('Cumulative:', 1953-len(remaining), '/ 1953')
