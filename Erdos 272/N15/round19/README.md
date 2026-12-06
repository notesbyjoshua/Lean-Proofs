# Erdős Problem #272 at n = 15, Round 19

Round 19 started from the 334 masks left open by the unchanged mode-22 verifier after the cheaper-certificate experiments. The C++ original and extended replay ledgers below refer to exact reflection representatives among the 1,953 classes with at least four covered seven-term progressions.

[CoreCaseIndex.lean](../CoreCaseIndex.lean) checks the numbering of the twelve seven-term progressions, the count of 1,953 canonical representatives, and that every 12-bit mask with at least four covered progressions has a representative in the catalogue.

## Replay results

Independent C++ replay accounts for **140 of the 334 inputs** in this round, including 2 recoloring certificates carried forward from the prior experiment. The selected trees account for 15,514,482 replayed nodes. The extended ledger has **194 open masks**. The original ledger has **325 open masks**. [Accepted cases](verified_new.json) · [Open masks](unresolved.json) · [Original-verifier ledger](unresolved_original.json) · [Attempt log](attempts.jsonl)

| Seven-term progressions covered | Starting masks | Open with original verifier | Open with extensions |
|---:|---:|---:|---:|
| 4 | 93 | 91 | 63 |
| 5 | 145 | 138 | 95 |
| 6 | 86 | 86 | 36 |
| 7 | 10 | 10 | 0 |
| **Total** | **334** | **325** | **194** |

The frontiers produced complete replayed trees for `191` (4,238,173 nodes), `702` (4,085,511 nodes), and `1276` (463,010 nodes). All seven-core cases are now covered by the extended ledger.

The short sweep attempted the other 324 masks and closed 48. The first rank-leaf retry closed 22 of 65 masks. The earlier capped retry timed out on all 105 attempted masks. The reordered coloring pass closed 13 of 82 masks. The combined ordering and overlap-forest pass closed 0 of 44 attempted masks. The packing and quota pilots tested those new bounds in controls. The selected trees used no packing or multiplier leaves.

## Mathematical rules

The `A` leaf reconstructs another independent color cover of the remaining pool. If there are fewer color classes than members still required, the branch cannot complete.

The `M` leaf gives sparse signed column directions. The checker requires one more direction than the rank deficit permits. It checks that the directions vanish on every eligible AP and forms exact integer bounds for the diagonal and off-diagonal residual entries. The positive-definiteness checks use the two- and three-direction minor inequalities. The generator searches individual core columns, differences of columns, and rectangle contrasts. The checker reads the proposed directions and recomputes their bounds from the branch state.

[RankCertificate.lean](../RankCertificate.lean) derives the comparison theorem from the size-110 full-row-rank result and the signed kernel on the active columns. It also proves the rounded reciprocal and signed residual bounds used in the integer replay. [RankSignatures.lean](../RankSignatures.lean) proves that a branch must hit a specified set if omitting it leaves fewer distinct column signatures than independent rows.

The `L` leaf gives nonnegative integer multipliers for the point quotas. Each remaining member contributes the sum of its multipliers for the quotas it qualifies for. The maximum for each independent color class bounds that class's contribution. Lean proves the inequality used by this leaf in [QuotaMultipliers.lean](../QuotaMultipliers.lean).

The `G` leaf uses the private points of rows containing a common seven-term progression to bound a one-direction moment. The 256-state table bounds the weight of disjoint private footprints. The other rows are bounded by weighted coloring. The checker calculates both contributions and adds the selected rows. [Private-point theorem and packing-table soundness](../PrivatePacking.lean)

## Splitting a search

The frontier driver saves the candidate, excluded, and selected sets at a hole in a proof tree. On resumption the generator regenerates quota and requirement state from the selected sets. Completed fragments survive further timeouts. The driver compares each fragment's ordered candidate list before grafting and sends the merged tree through the independent replayer before accepting a case. The end-to-end mathematical soundness audit of the inherited mode-22 replayer remains open.

The split run on mask `1128` produced the same 10,686-node certificate as an uninterrupted run. The packing check matched a direct AP enumeration on all 3,072 private footprints and reproduced the 256-entry Lean-checked sample table. The replay controls exercised packing leaves in an existing full certificate and rejected deliberately malformed rank and packing witnesses. The local weighted-quota control exercised a deficit only visible when two quotas were combined. [Replay controls](checks.log) · [Lean axiom output](lean-axioms.log)

In the 463,010-node tree for `1276`, the ordinary independent-color bound closed 413,043 nodes. Moving only that bound ahead of the spectral and rank tests reduced CPU time from 6.58 to 4.85 seconds on `1128` and from 12.57 to 8.10 seconds on `243`. The two trees still replayed 10,686 and 33,403 nodes. The controls that also used the new rank leaves took 3.24 and 6.55 CPU seconds. A compact replayer that tries the same coloring bound on the incoming pool replayed all 463,010 nodes of `1276` in 13.85 CPU seconds.

Overlap-based rank branching closed nine of twelve masks from the earlier timeout list under a longer search budget. Matched replays with the ordinary rank generator used 68,493 nodes for `1115` and 62,337 for `1260`. The overlap variant used 68,386 and 62,287 nodes in those two cases, so the retry yield should be interpreted together with the increased budget.

## Build and replay

Run from `Erdos 272/N15` using GCC 15 and Python 3.11 or later.

```sh
out=$(mktemp -d)
g++-15 -O3 -std=c++20 -march=native round15/verifier.laplacian.cpp -o "$out/ver22"
python3 cheap-certificates/recolor-leaf.py verifier round15/verifier.laplacian.cpp "$out/recolor-verifier.cpp"
python3 round19/rank-leaf.py verifier "$out/recolor-verifier.cpp" "$out/rank-verifier.cpp"
python3 round19/cache-avoiders.py "$out/rank-verifier.cpp" "$out/fast-verifier.cpp"
python3 round19/quota-leaf.py verifier "$out/fast-verifier.cpp" "$out/quota-verifier.cpp"
python3 round19/packing-leaf.py verifier "$out/quota-verifier.cpp" "$out/packing-verifier.cpp"
g++-15 -O3 -std=c++20 -march=native "$out/packing-verifier.cpp" -o "$out/packing-verifier"
sed 's/constexpr int M=8192;/constexpr int M=2240;/' "$out/packing-verifier.cpp" > "$out/compact-verifier.cpp"
python3 round19/early-colors.py "$out/compact-verifier.cpp" "$out/eager-verifier.cpp"
g++-15 -O3 -std=c++20 -march=native "$out/eager-verifier.cpp" -o "$out/eager-verifier"

python3 cheap-certificates/saturation-order.py round15/generator.laplacian.cpp "$out/ordered.cpp"
python3 cheap-certificates/recolor-leaf.py generator "$out/ordered.cpp" "$out/recolor.cpp"
python3 round19/cache-avoiders.py "$out/recolor.cpp" "$out/portfolio.cpp"
python3 round19/order-variants.py "$out/portfolio.cpp" "$out/variant.cpp"
python3 round19/rank-leaf.py generator "$out/portfolio.cpp" "$out/rank.cpp"
python3 round19/quota-leaf.py generator "$out/portfolio.cpp" "$out/quota.cpp"
python3 round19/packing-leaf.py generator "$out/rank.cpp" "$out/packing.cpp"
python3 round19/frontier-generator.py "$out/portfolio.cpp" "$out/frontier.cpp"
python3 round19/early-caps.py "$out/rank.cpp" "$out/quick-rank.cpp"
python3 round19/forest-branch.py "$out/rank.cpp" "$out/forest.cpp"
python3 round19/early-colors.py "$out/rank.cpp" "$out/eager-rank.cpp"
python3 round19/early-colors.py "$out/frontier.cpp" "$out/eager-frontier.cpp"
for name in portfolio variant rank quota packing frontier quick-rank forest eager-rank eager-frontier; do
  for capacity in 2112 4096 8192; do
    sed "s/^const int L=8192;/const int L=$capacity;/" "$out/$name.cpp" > "$out/$name$capacity.cpp"
    g++-15 -O3 -std=c++20 -march=native "$out/$name$capacity.cpp" -o "$out/$name$capacity"
  done
done
```

`run_round.py` records budgets and replays each emitted exact-mask certificate before adding it to a stage ledger. Its `--only-masks` argument takes a JSON array in a file. The alternate saturation-order stage uses `ORDER_VARIANT=2`. The forest generator tries to make an existing rank branch smaller by choosing separating witnesses with more overlap. It emits the existing forest certificate format. The frontier driver takes the parent directory of the numbered workspace so the same command can resume an interrupted mask. The archive script rereads the attempt digests and runs the unchanged verifier on every tree eligible for the original ledger.

Use the full-capacity verifier for arbitrary cases. The compact verifier above is sized for `1276`. The larger pools for `191` and `702` require a compact build with capacity at least 2,616 and 2,604 respectively. The final seven-core replays used a capacity of 2,688 for those two cases.

```sh
python3 run_round.py "$out/rank8192" "$out/packing-verifier" \
  --compact 2112 "$out/rank2112" --compact 4096 "$out/rank4096" \
  --baseline round19/unresolved.json --output "$out/retry" \
  --stage rank-retry --workers 4 --seconds 45 --node-cap 240000

python3 round19/frontier.py 191 "$out/frontier4096" "$out/packing-verifier" round19/frontiers \
  --workers 2 --seconds 90 --node-cap 220000 --task-limit 100
```

AI assisted with search code, Lean implementation, and documentation. The logs distinguish machine-checked lemmas, independently replayed cases, and unfinished branches.
