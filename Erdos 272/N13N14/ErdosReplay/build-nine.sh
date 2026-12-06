#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."
lake build Optional.AnchorReplay Optional.StarBridge \
  ErdosReplay.Cases.Case{0716,0717,0718,0719,0720,0721,0820,0821,0822,0823,0824}

runtime=$(mktemp -d)
trap 'rm -rf "$runtime"' EXIT
flags=(-shared -DLEAN_EXPORTING -O3 -fPIC)
extension=so
if [[ $(uname -s) == Darwin ]]; then
  export MACOSX_DEPLOYMENT_TARGET=99.0
  flags+=(-Wl,-no_data_const)
  extension=dylib
fi
plugin="$runtime/libAnchorCompute.$extension"
lake env leanc "${flags[@]}" -o "$plugin" \
  .lake/build/ir/AnchorCompute.c .lake/build/ir/ErdosReplay/Checker.c .lake/build/ir/Optional/Masks.c
lake env lean -R N13N14 --plugin="$plugin" -o .lake/build/lib/lean/ErdosReplay/NineBounds.olean \
  N13N14/ErdosReplay/NineBounds.lean
