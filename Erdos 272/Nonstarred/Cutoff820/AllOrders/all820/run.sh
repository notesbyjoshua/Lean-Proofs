#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 extra.py
python3 scaled.py
python3 general.py
for i in direct bridge pitch; do
 g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "$i.cpp" -o "$tmp/$i"
done
"$tmp/pitch"
python3 gen7.py | "$tmp/direct" > "$tmp/direct.log"
python3 generate.py | "$tmp/bridge" > "$tmp/bridge.log"
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys
for name,start,end in [('direct',820,999),('bridge',1000,14399)]:
 data=(Path(sys.argv[1])/(name+'.log')).read_text()
 print(name);print(data,end='')
 rows=[tuple(map(int,line.split())) for line in data.splitlines()]
 for a,b,c in rows:
  assert a==start and b>=a
  start=b+1
 assert start==end+1
 print(len(rows),'groups,',sum(x[2] for x in rows),'intervals')
PY
