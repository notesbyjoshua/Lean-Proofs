#!/usr/bin/env bash
set -euo pipefail
src="$(cd "${1:?Pass the all820 directory}" && pwd)"
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
python3 -B "$src/gen7.py" > "$tmp/fees"
for f in direct wide;do
 g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all "$f.cpp" -o "$tmp/$f"
 "$tmp/$f" "$f.tree" < "$tmp/fees"
done
