#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."
lake build Optional.LowerBounds Optional.RankCases Optional.SetStatement
lake build ErdosReplay.CoreBounds
bash N13N14/ErdosReplay/build-nine.sh
lake env lean -R N13N14 -o '.lake/build/lib/lean/Erdos272N=13and14.olean' 'N13N14/Erdos272N=13and14.lean'
lake env lean -R N13N14 -o .lake/build/lib/lean/ErdosReplay/Exact.olean N13N14/ErdosReplay/Exact.lean
lake env lean -R N13N14 -o .lake/build/lib/lean/ErdosReplay/SetExact.olean N13N14/ErdosReplay/SetExact.lean
