# Erdős 272 — Lean certificate integration draft

**Status: the certificate data and an executable Lean replay port have been written; no Lean compilation was possible in the authoring environment. This is not yet a Lean-verified upper bound.** In particular the soundness theorem for the compact replayer is missing, and the signed-incidence reduction still needs formalization. The source includes proposed `native_decide` declarations, not transcripts of successful Lean runs. GPT assisted substantially in the proof and implementation.

## Contents

- `ErdosReplay/Checker.lean`: a pure, fuel-bounded executable Lean implementation of all seven C++ replay formats (base and v1 share rules, v2, dynamic, dynamic2, repair, and anchor). It reconstructs pools and adjacency, checks each coloring, handles quota/requirement/pivot/weighted/dynamic rules, and consumes every required child. A successful replay is meant to return the exact number of consumed nodes. No C++ execution or external success flag is used by this port.
- `ErdosReplay/Cases/Case0000.lean` through `Case0824.lean`: actual certificate headers, ordered pools and packed node data, with a proposed `native_decide` acceptance theorem per certificate. `manifest.tsv` maps module names to source certificates and node counts.
- `ErdosReplay/Finite.lean`, `Coverage.lean`: check coverage of all required exact core classes up to reflection and all anchor positions. Coverage imports the individual modules and uses their actual header definitions, not a handwritten list of claimed exclusions. The coverage result alone does not prove soundness of the replay.
- `ErdosReplay/StarData.lean`: the 27 centered independent-color partitions for 13 and 14, with executable checks.
- `Optional/StarBridge.lean`: an intended discharge of the `star` hypotheses in the earlier `Erdos272N13N14_corrected.lean`, using its `independentCover_bound` theorem and independently checking coverage and pair incompatibility. It also checks agreement between the new bitmask AP/size definitions and the old ones. This optional adapter is not part of the default build, since the old Lean file is not bundled.
- `anchor13/`: twelve newly generated and independently C++-replayed n=13 anchor certificates and the C++ source used for this check.
- `pack_certificates.py`, `audit_packed.py`, `data_audit.txt`: reproducible certificate conversion and external data audit. These are not Lean proof dependencies. The original n=14 and n=13 core ZIP archives are needed only if regenerating or externally comparing the packed sources, not for the Lean replay.

## Actual data audit

| n | core trees | anchor trees | covered exact core reflection classes | total nodes |
|---|---:|---:|---:|---:|
|13|91|12|91/91|936,436|
|14|706|16|437/437|20,207,383|
|total|797|28|528/528|21,143,819|

All 825 packed header, pool, and node streams were compared against their original text files. The audit also checked the complete reflection coverage. The 27 star partitions were checked by independent Python enumeration before packing. The n=13 anchor C++ replayer accepted 12 trees totaling 4,483 nodes. Previous C++ replay records support the other trees. No Lean acceptance declaration has been executed yet.

## Build locally (Lean/Mathlib 4.19.0)

From the extracted project directory, with `elan` installed and network access to Mathlib:

```sh
lake update
lake exe cache get
lake build ErdosReplay.Checker
lake build ErdosReplay.Cases.Case0000
```

The first certificate is a short n=14 example. Fix any compiler/API errors in the checker before attempting every case. The file `manifest.tsv` identifies individual cases for targeted builds. To try the full project:

```sh
lake build
```

The full build will be computationally substantial. The replay port uses natural-number bitsets; its runtime and memory consumption have not been benchmarked. The generated sources are around 110 MB unpacked. Avoid launching all of the largest checks simultaneously if memory is limited. To use the optional star adapter, obtain the old combined Lean file, place it in the project root, and build it before importing it in `Optional/StarBridge.lean`. For example, after the library directory exists:

```sh
lake env lean -o .lake/build/lib/lean/Erdos272N13N14_corrected.olean Erdos272N13N14_corrected.lean
lake build ErdosReplay.StarData
lake env lean Optional/StarBridge.lean
```

The intended theorem names are `ErdosReplay.StarBridge.star13_bound` and `star14_bound`. Verify their types and `#print axioms` outputs, not just the absence of errors on the old conditional theorem.

## Remaining proof work

1. Compile the port and validate that its deterministic replay agrees with the original checker for every tree. Do not infer this from the successful packing audit.
2. Prove the checker sound in terms of `Valid`, `MaximalValid`, centered bounds, and the exact core conditions. This requires formal proofs of the coloring/cardinality bound, quota pruning, maximality hitting sets, the dynamic covered-AP rule, and exhaustive branch coverage, together with a correspondence between the bitsets and mathematical families. The anchor verifier similarly needs its nonstarred-family soundness proof. Checking a Boolean alone does not establish these implications.
3. Use the checked header coverage and soundness to discharge `four`, and the starred and anchor bounds to discharge `nine` (the anchor search assumes nonstarredness). Finish `rankReduction` independently. Then construct `UpperObligations` as a theorem rather than assuming it and derive the two unconditional exact-value theorems. No such completed theorem is asserted in this draft.

The files use `native_decide`, which has Lean's normal native-computation trust assumptions. They do not use foreign code or assert the truth of a C++ transcript as an axiom. Do not present the draft as fixing the feedback about the upper-bound hypotheses until the soundness and reduction obligations are proved and the full build is checked.
