#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=../../../.lake/gap-audit
mkdir -p "$out"
for file in increments medium prices pitch820; do
    "${CXX:-c++}" -O3 -std=c++17 -ftrapv "$file.cpp" -o "$out/$file"
done
"$out/medium"
"$out/increments" > "$out/increments.txt"
"$out/prices" > "$out/prices.txt"
"$out/pitch820"
python3 -B sieve.py
python3 -B uniform.py
python3 -B extended.py
python3 -B check820.py
