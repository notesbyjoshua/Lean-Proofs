# Erdős Problem #272 at n = 15, Round 18

Round 18 attempted all 347 masks left by Round 17. The original mode-22 C++ verifier accepted **11 new exact-mask certificates** with **1,380,236 replayed nodes**. The computational ledger records **1,617 of 1,953 reflection classes excluded (82.80%)**, with **336 open**. The mode-22 soundness audit still applies to these exclusions. [Remaining masks](unresolved.json) · [Accepted masks](verified_new.json) · [Attempt ledger](attempts.jsonl)

| Stage | Attempts | Workers | Generator timeout | Exclusions | Replayed nodes |
|---|---:|---:|---:|---:|---:|
| Priority seven-core run | 17 | 5 | 90 s | 3 | 624,054 |
| Sweep of the other masks | 330 | 5 | 9 s | 6 | 112,573 |
| Seven-core retry with reversed ties | 14 | 3 | 110 s | 2 | 643,609 |

The accepted seven-core masks were `127`, `319`, `701`, `1087`, `1150`. The priority run and the seven-core retry used a cap of 450,000 search nodes. The sweep used a cap of 160,000. Mask `191` reached the retry cap and remains open.

| Covered seven-term APs | New exclusions | Still open |
|---:|---:|---:|
| 4 | 3 | 93 |
| 5 | 1 | 145 |
| 6 | 2 | 86 |
| 7 | 5 | 12 |


## Reproduce or replay

Run from `Erdos 272/N15`. The generator and verifier were built with GCC 15 on Apple M2. The capacity variants use smaller bitsets, and the reversed-tie variants change the order in which vertices of equal degree are considered. The unchanged verifier reconstructs the exact-mask pool and checks each tree.

```sh
build_dir=$(mktemp -d)
output_dir=$(mktemp -d)
g++-15 -O3 -std=c++17 round15/generator.laplacian.cpp -o "$build_dir/gen22"
g++-15 -O3 -std=c++17 round15/verifier.laplacian.cpp -o "$build_dir/ver22"
for capacity in 2112 4096; do
  sed "s/^const int L=8192;/const int L=$capacity;/" round15/generator.laplacian.cpp \
    > "$build_dir/gen$capacity.cpp"
  sed 's/sort(ds.begin(),ds.end());/sort(ds.begin(),ds.end(),[](auto x,auto y){return x.first == y.first ? x.second > y.second : x.first < y.first;});/' \
    "$build_dir/gen$capacity.cpp" > "$build_dir/gen${capacity}reverse.cpp"
  g++-15 -O3 -std=c++17 -mcpu=apple-m2 "$build_dir/gen$capacity.cpp" -o "$build_dir/gen$capacity"
  g++-15 -O3 -std=c++17 -mcpu=apple-m2 "$build_dir/gen${capacity}reverse.cpp" -o "$build_dir/gen${capacity}reverse"
done

python3 run_round.py "$build_dir/gen22" "$build_dir/ver22" \
  --compact 2112 "$build_dir/gen2112" --compact 4096 "$build_dir/gen4096" \
  --baseline round17/unresolved.json --output "$output_dir" --only-masks round18/seven.json \
  --stage seven-core --workers 5 --seconds 90 --node-cap 450000
python3 run_round.py "$build_dir/gen22" "$build_dir/ver22" \
  --compact 2112 "$build_dir/gen2112reverse" --compact 4096 "$build_dir/gen4096reverse" \
  --baseline round17/unresolved.json --output "$output_dir" --only-masks round18/other.json \
  --stage reverse-sweep --workers 5 --seconds 9 --node-cap 160000
python3 run_round.py "$build_dir/gen22" "$build_dir/ver22" \
  --compact 2112 "$build_dir/gen2112reverse" --compact 4096 "$build_dir/gen4096reverse" \
  --baseline round17/unresolved.json --output "$output_dir" --only-masks round18/seven-retry.json \
  --stage seven-core-reverse --workers 3 --seconds 110 --node-cap 450000
"$build_dir/ver22" round18/certificates/*.txt
```

Omit `-mcpu=apple-m2` on other platforms. Wall-clock cutoffs can change which masks finish.

## Lean checks

Lean 4.19.0 checked that every positive row dependence under the structural hypotheses forces one of nine AP patterns. It verified all nine capacity certificates, which bound the family size below 110 for nonstarred admissible families. The combined result is full row rank at size 110 for the inclusion-maximal, anchor-free nonstarred case. [Lean axiom output](lean-axioms.log) · [Proof and build commands](../README.md#lean-results-for-n--15)
