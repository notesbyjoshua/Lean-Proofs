# Erdős 272 — Lean certificate integration draft

**Status.** Lean 4.19.0 verifies the lower bounds, the centered and forced-nine bounds, the exceptional exclusions, the signed-incidence reduction, and the general packed core checker. The exact-value module connects the archive to these results. The full archive build and the final axiom audit remain pending. See [FORMALIZATION_PROGRESS.md](FORMALIZATION_PROGRESS.md). GPT assisted substantially in the proof and implementation.

## Contents

- `ErdosReplay/Checker.lean`: a pure, fuel-bounded executable Lean implementation of all seven C++ replay formats (base and v1 share rules, v2, dynamic, dynamic2, repair, and anchor). It reconstructs pools and adjacency, checks each coloring, handles quota/requirement/pivot/weighted/dynamic rules, and consumes every required child. A successful replay is meant to return the exact number of consumed nodes. No C++ execution or external success flag is used by this port.
- `ErdosReplay/Cases/Case0000.lean` through `Case0824.lean`: actual certificate headers, ordered pools and packed node data, with a proposed `native_decide` acceptance theorem per certificate. `manifest.tsv` maps module names to source certificates and node counts.
- `ErdosReplay/Finite.lean`, `Coverage.lean`: check coverage of all required exact core classes up to reflection and all anchor positions. Coverage imports the individual modules and uses their actual header definitions, not a handwritten list of claimed exclusions. The coverage result alone does not prove soundness of the replay.
- `ErdosReplay/StarData.lean`: the 27 centered independent-color partitions for 13 and 14, with executable checks.
- `Optional/LowerBounds.lean` checks both explicit lower-bound witnesses.
- `Optional/StarBridge.lean` and `Optional/Partitions.lean` verify the original 27 centered partitions and prove the two `star` bounds.
- `Optional/AnchorRules.lean` proves soundness of size, coloring, common-center and exhaustive split nodes. `Optional/AnchorReplay.lean` decodes packed anchor streams and rechecks them against these rules. `ErdosReplay/AnchorExample.lean` derives a bound from one checked exceptional certificate.
- `ErdosReplay/NineBounds.lean` applies the sound packed checker to all 11 forced-nine certificates.
- `Optional/SignedIncidence.lean`, `Optional/RankRows.lean`, `Optional/RankSupport.lean`, and `Optional/RankCases.lean` prove the rank reduction at both sizes. The support scan uses the cancellation equations and maximality.
- `Optional/CoreCapacity.lean` and `Optional/PackedCoreState.lean` prove quota inequalities and packed state rules. `Optional/CoreReflection.lean` and `Optional/CoreCoverage.lean` prove reflection invariance and the soundness of a header-coverage scan. `Optional/PackedCoreExample.lean` and `Optional/CoreColorExample.lean` derive bounds from two archived core cases. `Optional/CoreTraversal.lean` proves the replay recursion from local decision soundness, and `Optional/CorePruning.lean` proves the pruning loops preserve a tracked family under the decoded quota bounds.
- `anchor13/`: twelve newly generated and independently C++-replayed n=13 anchor certificates and the C++ source used for this check.
- `pack_certificates.py`, `audit_packed.py`, `data_audit.txt`: reproducible certificate conversion and external data audit. These are not Lean proof dependencies. The original n=14 and n=13 core ZIP archives are needed only if regenerating or externally comparing the packed sources, not for the Lean replay.

## Actual data audit

| n | core trees | anchor trees | covered exact core reflection classes | total nodes |
|---|---:|---:|---:|---:|
|13|91|12|91/91|936,436|
|14|706|16|437/437|20,207,383|
|total|797|28|528/528|21,143,819|

All 825 packed header, pool, and node streams were compared against their original text files. The audit also checked the complete reflection coverage. The 27 star partitions were checked by independent Python enumeration before packing. The n=13 anchor C++ replayer accepted 12 trees totaling 4,483 nodes. Previous C++ replay records support the other trees. See the progress file for Lean replay results.

## Build locally (Lean/Mathlib 4.19.0)

From this directory, with Elan installed:

```sh
lake exe cache get
lake build Optional ErdosReplay.AnchorExample
bash ErdosReplay/build-nine.sh
lake env lean Erdos272N=13and14.lean
```

The **Compile Erdos 272 mathematics** workflow runs these checks without the full certificate replay. The existing **Verify Erdos 272** workflow remains available for packed replay. Run an individual replay or the full project locally with:

```sh
lake build ErdosReplay.Cases.Case0000
bash ErdosReplay/build-exact.sh
```

The generated sources occupy around 110 MB. The full replay covers 21,143,819 search nodes.

## Remaining proof work

See [FORMALIZATION_PROGRESS.md](FORMALIZATION_PROGRESS.md) for the status of each `UpperObligations` field and the remaining steps to the unconditional exact-value theorems.

The finite checks use Lean 4.19.0's `native_decide`, which relies on `Lean.ofReduceBool`. The mathematical checker proofs use ordinary Lean theorems.
