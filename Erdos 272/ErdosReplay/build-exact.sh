#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
lake build ErdosReplay.CoreBounds
bash ErdosReplay/build-nine.sh
lake env lean -o '.lake/build/lib/lean/Erdos272N=13and14.olean' 'Erdos272N=13and14.lean'
lake env lean ErdosReplay/Exact.lean
