# Erdős Problem #272 at n = 15, Round 17

Round 17 attempted all 395 masks left by Round 16. The original mode-22 C++ verifier accepted **48 new exact-mask certificates** totaling **2,521,360 replayed nodes**. The cumulative computational ledger records **1,606 of 1,953 reflection classes excluded (82.23%)**. **347** remain. These exclusions are conditional on the mathematical premises of mode 22 and its checker soundness. [Open masks](unresolved.json) · [New exclusions](verified_new.json) · [Attempt ledger](attempts.jsonl)

| Stage | Attempts | Workers | Generator timeout | Node cap | Exclusions | Replayed nodes |
|---|---:|---:|---:|---:|---:|---:|
| Mask 1215 | 1 | 1 | 200 s | 650,000 | 1 | 125,881 |
| Mask 703 | 1 | 1 | 210 s | 650,000 | 0 | 0 |
| Full sweep of the other masks | 393 | 6 | 9 s | 160,000 | 30 | 686,000 |
| Mask 703 reverse tie order | 1 | 1 | 240 s | 650,000 | 0 | 0 |
| Mask 703 deep run | 1 | 1 | 620 s | 1,800,000 | 1 | 729,522 |
| Targeted seven-core retry | 8 | 3 | 36 s | 300,000 | 8 | 546,434 |
| Sweep of the remaining seven-core masks | 25 | 5 | 36 s | 300,000 | 8 | 433,523 |

The deeper run for `703` replayed 729,522 nodes. The run for `1215` replayed 125,881 nodes. The ledger now has no open masks with eight or more covered seven-term APs.

| Covered seven-term APs | New exclusions | Still open |
|---:|---:|---:|
| 4 | 3 | 96 |
| 5 | 7 | 146 |
| 6 | 5 | 88 |
| 7 | 31 | 17 |
| 8 | 2 | 0 |

## Reproduce or replay

Run from `Erdos 272/N15`. The search used GCC 15 on an Apple M2. The generator's bitset capacity selects the storage size, and the original verifier independently reconstructs and checks each exact-mask tree.

```sh
build_dir=$(mktemp -d)
output_dir=$(mktemp -d)
g++-15 -O3 -std=c++17 round15/generator.laplacian.cpp -o "$build_dir/gen22"
g++-15 -O3 -std=c++17 round15/verifier.laplacian.cpp -o "$build_dir/ver22"
for capacity in 2048 2112 4096; do
  sed "s/^const int L=8192;/const int L=$capacity;/" round15/generator.laplacian.cpp \
    > "$build_dir/gen$capacity.cpp"
  g++-15 -O3 -std=c++17 -mcpu=apple-m2 "$build_dir/gen$capacity.cpp" -o "$build_dir/gen$capacity"
done
printf '[1215]\n' > "$build_dir/1215.json"
printf '[703]\n' > "$build_dir/703.json"
python3 -c 'import json; from pathlib import Path; print(json.dumps([m for m in json.loads(Path("round16/unresolved.json").read_text()) if m not in (703, 1215)]))' \
  > "$build_dir/other-masks.json"

python3 run_round.py "$build_dir/gen2048" "$build_dir/ver22" \
  --baseline round16/unresolved.json --output "$output_dir" --only-masks "$build_dir/1215.json" \
  --stage eight-core --workers 1 --seconds 200 --node-cap 650000
python3 run_round.py "$build_dir/gen2112" "$build_dir/ver22" \
  --baseline round16/unresolved.json --output "$output_dir" --only-masks "$build_dir/703.json" \
  --stage eight-core-deep --workers 1 --seconds 620 --node-cap 1800000
python3 run_round.py "$build_dir/gen22" "$build_dir/ver22" \
  --compact 2112 "$build_dir/gen2112" --compact 4096 "$build_dir/gen4096" \
  --baseline round16/unresolved.json --output "$output_dir" --only-masks "$build_dir/other-masks.json" \
  --stage full-pass --workers 6 --seconds 9 --node-cap 160000
python3 run_round.py "$build_dir/gen22" "$build_dir/ver22" \
  --compact 2112 "$build_dir/gen2112" --compact 4096 "$build_dir/gen4096" \
  --baseline round16/unresolved.json --output "$output_dir" --only-masks round17/followup-masks.json \
  --stage seven-core-retry --workers 3 --seconds 36 --node-cap 300000
python3 run_round.py "$build_dir/gen22" "$build_dir/ver22" \
  --compact 2112 "$build_dir/gen2112" --compact 4096 "$build_dir/gen4096" \
  --baseline round16/unresolved.json --output "$output_dir" --only-masks round17/seven-core-sweep-masks.json \
  --stage seven-core-sweep --workers 5 --seconds 36 --node-cap 300000
```

Omit `-mcpu=apple-m2` on other platforms. Wall-clock cutoffs can give a different ledger. The stored trees can be checked directly with the original verifier.

```sh
"$build_dir/ver22" round17/certificates/*.txt
```

## Lean checks

Lean 4.19.0 compiled the AP coordinate identities and `rankReduction15`. The latter exhausts the low-core branch for a hypothetical family of size at least 110. Lean also compiled a rank-deficient 49-member, eight-core family satisfying inclusion-maximality, nonstarredness and both anchor exclusions. The axiom output records the standard Lean dependencies, including the native Boolean reduction used by the finite checks. [Lean axiom output](lean-axioms.log) · [Source modules and build commands](../README.md#lean-results-for-n--15)
