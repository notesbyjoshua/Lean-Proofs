"""Emit untrusted base-2^17 rows and kernel checks for the first pitch column."""
from math import gcd
from pathlib import Path

M = 449
arr = [0]*(M+1)
rows, diag = [], []
for a in range(M+1):
    if a:
        s = 0
        for b in range(1,M+1):
            s += gcd(a,b) == 1
            arr[b] += s
    rows.append(sum(v << (17*i) for i,v in enumerate(arr)))
    diag.append(arr[a])

def tree(l,u):
    if u == l:
        return str(rows[l])
    m = (l+u)//2
    return f'(if a ≤ {m} then {tree(l,m)} else {tree(m+1,u)})'

template = Path(__file__).with_name("PitchData.in").read_text()
blocks = []
steps = []
for j in range(0,450,15):
    blocks.append(f'''private theorem block{j} : every (fun i => check (i+{j})) 14 = true := by
  decide +kernel
''')
    steps.append(f'''  by_cases h{j} : a ≤ {j+14}
  · have h := every_ok _ _ block{j} (a-{j}) (by omega)
    rwa [show a-{j}+{j} = a by omega] at h''')
Path(__file__).with_name("PitchData.lean").write_text(
    template.replace("@ROWS@",tree(0,M)).replace("@DIAG@",str(sum(v << (17*i) for i,v in enumerate(diag))))
    .replace("@BLOCKS@","\n".join(blocks)).replace("@STEPS@","\n".join(steps)))
