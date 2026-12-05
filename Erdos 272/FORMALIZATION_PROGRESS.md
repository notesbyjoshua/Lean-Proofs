# Erdős #272 formalization progress

Lean and Mathlib are pinned to 4.19.0. The exact-value targets are `ExactValue 13 82` and `ExactValue 14 95`. Lean checked both lower-bound witnesses in `Optional/LowerBounds.lean`.

| Obligation | Status |
| --- | --- |
| `star` | Proved for both sizes. The proof checks coverage, independence, and the centered cardinality limit for all 27 archived partitions. |
| `nine` | `ErdosReplay/NineBounds.lean` supplies the 11 packed cases and covers starts 0–4 for 13 and 0–5 for 14 using `Fin`. The list-based sound checker and packed exceptional example compile. Both `nine13_bound` and `nine14_bound` compiled with all 11 certificates rechecked. The starred branch uses the two verified centered-family bounds. |
| `rankReduction` | Proved for both sizes as `rankReduction13` and `rankReduction14`. The proof checks the signed kernel, bounds the active positive coordinates under `¬ Four`, and proves that any dependence on AP rows forces an exceptional or forced-nine configuration. |
| `four` | The general theorem `acceptsCore_sound` compiles. It turns successful replay into the bound for every maximal nonstarred family fitting the header. `ErdosReplay/CoreBounds.lean` instantiates this theorem through the coverage checker and links all 797 archived acceptance declarations. The full archive build is pending. |

## Proof audit

`decodeMask_and` identifies bitwise intersection with intersection of decoded subsets, and `decodeMask_inj` and `decodeMask_surj` identify masks below `2^n` bijectively with subsets. Excluding the empty set is harmless for these maxima since any family that contains it has at most one member. The AP enumerator uses zero-based start, positive step, and positive length. A full equivalence between the enumerated masks and a separate set-theoretic AP predicate remains to be formalized.

The unconditional membership claim fails for both expansion formulas, even for maximal nonstarred families on either ground-set size. In zero-based coordinates take the family with members \(P=\{0,\ldots,k\}\), \(\{k,k+1\}\), and \(\{0,k+1\}\), with \(k=4\) or \(8\). Its pairwise intersections are singletons and its total intersection is empty. Any maximal extension still contains \(P\) and omits the shorter expansion row \(\{0,\ldots,k-1\}\), since the latter misses \(\{k,k+1\}\). These counterexamples are checked in `Optional/ExpansionMembership.lean`. The obstruction to membership already occurs in the three-set starting family.

The replacement is substitution in the full feature space. Its incidence rows are triangular when ordered by mask value, since a proper submask is smaller than its container. Hence a substituted dependence vanishes exactly when each coordinate coefficient cancels, including coordinates indexed by masks outside the family. `Optional/ExpansionRows.lean` verifies the concrete coefficients of the five- and nine-term expansions. `Optional/RankRows.lean` checks the finite classification needed under `¬ Four` and applies the substitution theorem to the family’s AP rows. `Optional/RankSupport.lean` scans possible supports of the coefficients on five- and nine-term APs. A feature coordinate with a unique nonzero contribution forces the corresponding feature mask into the family by cancellation. For a known AP member, the scan also enumerates every possible trace made by a family member inside it. Any subprogression that hits every admissible trace is a family member by maximality. Both inference rules are proved before the support scans are evaluated. If none of the three configurations occurs, the scan eliminates all five- and nine-term coefficients, and triangularity eliminates the remaining coefficients.

`Optional/RankReduction.lean` verifies the signed kernel at both sizes. In the absence of four covered seven-term progressions, the active positive features are the empty feature, the pairs and at most three covered seven-term progressions. The positive incidence map is injective outside the three configurations, which gives the desired bounds by rank-nullity.

An anchor common-center leaf applies to a nonstarred ambient family. The forced-nine bounds use the proved `star` bounds for starred families and the anchor proof for the remaining families.

## Core replay

`Optional/CoreBits.lean` proves membership and distinctness for the executable index enumerator, exact counts for bounded masks, the semantics of `filterBits`, and agreement of the executable AP table with the mathematical one on both ground sets.

`Optional/CoreContext.lean` derives candidate-pool completeness and uniqueness, exact adjacency, and every static requirement witness from a successful setup and a family that fits the header. `Optional/CoreContextQuotas.lean` identifies the packed AP and qualification masks, proves the static and dynamic budgets and incremental pruning costs, and supplies the dynamic requirement witnesses. Dynamic bookkeeping counts selected non-APs by intersecting the selected mask with the precomputed mask of non-APs through each center.

`Optional/CoreDispatcher.lean` derives local decision soundness from the executable node checks for every supported tag. It uses the quota and cost bounds to justify pruning before applying the node rules. The quota branch explicitly checks the number of qualifying colors left outside its proposed hit set. The legacy summed-quota tag `U` was removed from the accepted format after checking that it appears in none of the 797 archived core trees. The recursion in `Optional/CoreTraversal.lean` then proves `acceptsCore_sound`.

`ErdosReplay/CoreBounds.lean` lists every archived core certificate with its own Lean acceptance declaration and uses the reflection-aware coverage checker to supply the four-core bounds. `ErdosReplay/Exact.lean` specializes the combined conditional theorems to those bounds and requests `#print axioms` for each exact value. A separate local Lean run checked reflection-aware coverage at both sizes using the 797 actual header values. The lightweight build uses the general theorem on archived examples while the full verification workflow runs the archive and exact-value target.

## Reproduction and axiom audit

Run `lake build Optional` to check the mathematical modules independently of the full archive. Run `bash ErdosReplay/build-exact.sh` to build the archive, check the forced-nine cases, compile the combined module, and compile and audit the two exact-value declarations. The full archive contains over 21 million search nodes.

The updated executable accepted `Case0000`, `Case0011`, `Case0208`, `Case0628`, and `Case0699` locally. A separate Lean check applied `acceptsCore_sound` to the dynamic replay of `Case0699` and reported `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`. The complete `lake build Optional` passed on Lean and Mathlib 4.19.0. It instantiates `acceptsCore_sound` with the actual `Case0000` and `Case0208` acceptance declarations. The combined file compiled with `exact13_of_four` and `exact14_of_four`. `#print axioms` reports `propext`, `Classical.choice`, and `Quot.sound` for `coreStep_sound`. The general acceptance and coverage theorems and the combined conditional theorems also report `Lean.ofReduceBool`. The latter comes from Lean 4.19.0's `native_decide` on the finite checks. The full build is running in the [parallel GitHub Actions verification](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/47466767193) at commit `99e1d82`. Its final job checks all 825 compiled certificate modules, builds `ErdosReplay/Exact.lean`, checks the types of both unconditional declarations, and audits their axioms. Local duplicate replay jobs were stopped after the parallel run was confirmed active. The unconditional compilation and axiom audit are pending that final job.

## AI disclosure

ChatGPT GPT-6.2 assisted with mathematical arguments, computational searches, certificate development, Lean formalization, and documentation.
