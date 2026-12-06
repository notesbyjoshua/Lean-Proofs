# Erdős Problem #272 at n = 15, Round 16

The round attempted every mask in the 511-mask Round 15 ledger. The original mode-22 C++ verifier accepted **116 additional exact-mask certificates** covering 3,168,124 replayed search nodes. The cumulative ledger records **1,558 of 1,953 reflection classes excluded (79.77%)**, with **395 open**. The exclusions use the rank and checker premises of the prior search. [Unresolved masks](unresolved.json) · [New exclusions](verified_new.json) · [Attempt ledger](attempts.jsonl)

| Stage | Masks tried | Workers | Generator timeout | Node cap | Replayed exclusions | Replayed nodes |
|---|---:|---:|---:|---:|---:|---:|
| Initial sweep | 511 | 6 | 12 s | 160,000 | 74 | 937,844 |
| Compact retry | 27 | 2 | 40 s | 400,000 | 27 | 1,004,046 |
| Compact follow-up | 16 | 2 | 35 s | 350,000 | 15 | 1,226,234 |
| Mask 703 retry | 1 | 1 | 95 s | 400,000 | 0 | 0 |

| Covered seven-term APs | New exclusions | Still open |
|---:|---:|---:|
| 4 | 0 | 99 |
| 5 | 45 | 153 |
| 6 | 29 | 93 |
| 7 | 24 | 48 |
| 8 | 13 | 2 |
| 9 | 5 | 0 |

Both prior holdouts `1167` and `1223` closed. The round closed all five remaining nine-core masks. The eight-core masks `703` and `1215` are still open. No timeout was counted as an exclusion.

## Reproduce the search or replay the checkpoint

Run the commands from `Erdos 272/N15`. The stored trees were checked with GCC 15 on Apple M2. A search may reach a different wall-clock limit on another machine.

```sh
build_dir=$(mktemp -d)
output_dir=$(mktemp -d)
g++-15 -O3 -std=c++17 round15/generator.laplacian.cpp -o "$build_dir/gen22"
g++-15 -O3 -std=c++17 round15/verifier.laplacian.cpp -o "$build_dir/ver22"
python3 run_round.py "$build_dir/gen22" "$build_dir/ver22" --output "$output_dir"

sed 's/^const int L=8192;/const int L=2048;/' round15/generator.laplacian.cpp > "$build_dir/generator.compact.cpp"
g++-15 -O3 -std=c++17 -mcpu=apple-m2 "$build_dir/generator.compact.cpp" -o "$build_dir/gen22compact"
python3 run_round.py "$build_dir/gen22compact" "$build_dir/ver22" --output "$output_dir" \
  --stage compact-retry --only-masks round16/retry-masks.json --max-pool 2048 \
  --workers 2 --seconds 40 --node-cap 400000
python3 run_round.py "$build_dir/gen22compact" "$build_dir/ver22" --output "$output_dir" \
  --stage compact-followup --only-masks round16/followup-masks.json --max-pool 2048 \
  --workers 2 --seconds 35 --node-cap 350000
python3 run_round.py "$build_dir/gen22" "$build_dir/ver22" --output "$output_dir" \
  --stage eight-core-outlier --only-masks round16/outlier-mask.json \
  --workers 1 --seconds 95 --node-cap 400000
```

Omit `-mcpu=apple-m2` on another platform. Tightening the generator's bitset capacity preserved the format. For mask `947` the two versions produced byte-identical certificate trees, and the original verifier accepted both. The round used the original verifier for every stored tree.

To replay the stored checkpoint, run the verifier on the certificate files directly.

```sh
"$build_dir/ver22" round16/certificates/*.txt
```

The runner records one result per stage and mask in `attempts.jsonl`. Reusing a stage skips its recorded attempts. A new stage can retry open masks with another budget. Each accepted tree has an exact-mask header, a replayed node count, and a SHA-256 digest in the attempt log. The replayer also rejected a copy of a verified tree with an extra trailing node.


## Lean checks

Lean 4.19.0 checked the 109-member lower-bound witness, the signed kernel, the five- or nine-term dependence for the low-core case, and the row-expansion and unique-contribution membership lemmas. The exact upper bound and a formal soundness proof of the mode-22 checker remain open. [Lean axiom output](lean-axioms.log) · [Proof files and commands](../README.md#lean-results-for-n--15)
