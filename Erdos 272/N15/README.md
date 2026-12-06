# Erdős Problem #272 at n = 15

The target is $t(15)=109$. Szabó's construction gives 109, and the witness is checked in Lean. The remaining upper-bound work concerns a hypothetical admissible family of at least 110 members.

## Current checkpoint

Round 23 records **1,836 of 1,953 core configurations** covered by the extended C++ replay ledger, with **117 open** (52 four-core, 51 five-core, and 14 six-core). The original C++ verifier ledger still covers **1,628**, with **325 open**. Rounds 22 and 23 added twelve split/resume frontier certificates for six-core masks; all passed exact-mask replay. [Round 23 results](round23/README.md) · [Open masks](round23/unresolved.json) · [Round 22 checkpoint](round22/README.md) · [Original-verifier ledger](round19/unresolved_original.json)

Round 18 attempted the 347 open masks from Round 17. The original verifier accepted 11 additional certificates, leaving 336 open at that checkpoint. [Round 18 notes](round18/README.md) · [Round 17 checkpoint](round17/README.md)

## Cheaper certificate experiments

Two spot checks after Round 18 closed masks `446` and `671` through the unchanged verifier, leaving **334** open on the original-verifier ledger. Saturation-based ordering reduced the replayed node counts on its two controls. Experiments on the rank deficit, private-point packing, and rectangle contrasts produced three exact local witnesses in sampled branches. These local witnesses did not close their full masks. [Benchmarks and latest ledger](cheap-certificates/README.md)

## Round 15 checkpoint

The Round 15 archive comes from the ChatGPT Math conversation “Check n13 n14 conjectures.” It contains the unchanged mode-22 spectral generator and C++ replayer, six input batches, 21 certificates, and the pre- and post-round ledgers. The round excluded 12 five-core and nine six-core configurations and replayed 337,754 search nodes. Masks `1167` and `1223` remain open. Mask `3139` closed on retry. [Round notes](round15/README.md) · [Unresolved masks](round15/unresolved.json) · [New exclusions](round15/verified_new.json)

The earlier messages record 1,404 exclusions after Round 13 and 1,421 after Round 14. Round 13 explored a stronger inequality for five-core configurations with one surplus incidence column. The following rounds used the existing spectral solver. By the end of Round 15, five- and six-core configurations accounted for 320 of the 511 open masks.

The 21 Round 15 certificates were replayed locally with GCC 15. The six replay logs matched the archived case counts and node totals, and running `audit.py` on those results reproduced the same 511-mask ledger. A separate enumeration of the 12 seven-term APs and their reflection orbits confirmed the total of 1,953 classes with at least four cores.

The search combined the compatibility graph, exact covered-core constraints, maximality witnesses, quotas, and coloring with signed-incidence rank and spectral pruning. The stored C++ verifier checks the newer rules, including forest constraints on incidence columns and weighted spectral bounds. The soundness of those rules and the inherited structural and anchor reductions are part of the remaining mathematical audit. Round 15 carries forward the earlier exclusions in its ledger. Its files include the 21 new certificates from this round.

The reusable starting points in Lean are the [set-theoretic statement bridge](../Optional/SetStatement.lean), [signed-incidence lemmas](../Optional/SignedIncidence.lean), [row substitution](../Optional/RowSubstitution.lean), and the [certified architecture for $n=13,14$](../N13N14/Erdos272N=13and14summary.md). The existing Lean replay checks the earlier certificate formats. The Round 15 verifier takes mode `22` files for $n=15$.

## Lean results for n = 15

`LowerBound.lean` proves the set-theoretic lower bound of 109. `Kernel.lean` checks the signed-incidence kernel on all 32,767 nonempty masks and confines dependence to AP members. `Rank.lean` gives a nonzero five- or nine-term coefficient for a hypothetical family of size at least 110 covering at most three seven-term APs.

`Rows.lean` proves the row expansions and the membership rule for a unique nonzero contribution. `Coordinates.lean` derives the resulting cancellation equations, and `LongRows.lean` extends them to all APs by checking the ten- and thirteen-term expansions. `Support.lean` proves `rankReduction15`. An inclusion-maximal nonstarred admissible family with at least 110 members contains an exceptional anchor, contains a forced nine-term anchor, or covers at least four seven-term APs. The proof uses cancellation and maximality to establish membership of the rows added during the support scan.

`RankObstruction.lean` checks a rank-deficient admissible family of size 49 that is inclusion-maximal, is nonstarred, covers eight seven-term APs, and avoids both anchor types. A high-core full-rank proof needs more than these structural conditions.

Round 18 proves full row rank at size 110 for inclusion-maximal nonstarred admissible families avoiding both anchor types. `FullRank.lean` derives the coordinate restrictions on all possible dependencies. `RankSearch.lean` proves the support scan sound, and `RankCatalogue.lean` checks that every surviving support forces one of nine patterns. `RankCapacityResults.lean` checks that a nonstarred admissible family containing any of these patterns has at most 109 members. `SizedRank.lean` combines the results.

The arguments use Lean 4.19.0. An end-to-end soundness proof of the mode-22 checker and the remaining upper-bound cases are still open. [Rank and spectral arguments](rank-and-spectral-rules.md) · [Round 18 Lean axiom output](round18/lean-axioms.log) · [Capacity certificate format](rank-capacity/README.md)

Run the following from `Erdos 272`.

```sh
lake build Optional.SetStatement Optional.SignedIncidence Optional.RowSubstitution Optional.CoreRules ErdosReplay.Finite
n15_build=$(mktemp -d)
mkdir -p "$n15_build/N15"
lake env lean N15/LowerBound.lean
lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in Kernel Rank Rows Coordinates LongRows Support RankObstruction \
    FullRank RankSearch RankPatterns RankCatalogue RankCapacity PackedRankCapacity \
    RankCapacityResults SizedRank TightRank FourCoreRank RankDeficit \
    RankDeficitEnergy RankDeficitMinors RankCertificate RankSignatures QuotaMultipliers \
    PrivatePacking PackingExample CoreCaseIndex; do
    lean -o "$1/N15/$module.olean" "N15/$module.lean" || exit
  done
' _ "$n15_build"
```
