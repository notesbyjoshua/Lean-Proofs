# Erdős #272 formalization progress

Lean and Mathlib are pinned to 4.19.0. The exact-value targets are `ExactValue 13 82` and `ExactValue 14 95`. Lean checked both lower-bound witnesses in `Optional/LowerBounds.lean`.

| Obligation | Status |
| --- | --- |
| `star` | Proved for both sizes. The proof checks coverage, independence, and the centered cardinality limit for all 27 archived partitions. |
| `nine` | The new anchor checker interprets a packed tree using sound size, coloring, common-center, and exhaustively split nodes. The split proof carries the selected anchors and the residual pool as explicit finite sets. The original executable replay passed for all 11 packed forced-nine cases. The sound checker accepted the packed exceptional case `Case0813`, and `ErdosReplay/AnchorExample.lean` derives the corresponding family-size bound. The all-case sound recheck was attempted locally and stopped before it completed. The case-by-case discharge is pending. |
| `rankReduction` | The signed Gram argument gives support on the zero diagonal and annihilation of the negative features. Rank-nullity bounds the family size by the positive rank and the nullity on the restricted coordinates. The concrete Möbius feature identity, classification of dependencies, and implication to the three configurations remain to be assembled. |
| `four` | Supporting lemmas prove maximality produces an incompatible member for a missing candidate, the centered quota with admissible added APs, and compatibility with a covered core. An 11-term AP contained in a family member forces at least four covered 7-term APs at both sizes. Soundness of the packed core replay and its exhaustive coverage remain open in Lean. |

## Proof audit

`decodeMask_and` identifies bitwise intersection with intersection of decoded subsets, and `decodeMask_inj` and `decodeMask_surj` identify masks below `2^n` bijectively with subsets. Excluding the empty set is harmless for these maxima since any family that contains it has at most one member. The AP enumerator uses zero-based start, positive step, and positive length. A full equivalence between the enumerated masks and a separate set-theoretic AP predicate remains to be formalized.

The five- and nine-term expansion checks in the combined draft verify row identities in the coordinate space. To use an identity as a dependence among present rows, every mask on its right-hand side must be in the family or accounted for by a proved substitution. Containment of an AP alone does not imply its membership in a maximal family. Maximality does imply membership after proving compatibility with every member, and `incompatible_of_not_mem` gives the contrapositive used in the core argument. The AP-subfamily rank bound and classification must supply this bridge for the concrete expansion identities.

An anchor common-center leaf applies to a nonstarred ambient family. The final forced-nine bound must handle starred families using the proved `star` bounds, then apply the anchor proof to the remaining families.

## Reproduction and axiom audit

Run `lake build Optional` in this directory. The targeted build `lake build ErdosReplay.AnchorExample` verifies one packed certificate and its mathematical consequence. The separate mathematics workflow builds that target independently of the 825 replay modules. The original workflow remains the entry point for the full packed replay. The archived tree data and header coverage remain in the existing replay tree. The local replay checks covered `Case0000`, the 11 forced-nine certificates, and `Case0813`. Full 825-tree replay status remains unverified in this checkout. The independent modules compiled. The combined draft was attempted separately and did not complete locally.

For `lower13` and `lower14`, Lean reports `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`. Lean reports `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool` for both starred bounds. The last assumption comes from `native_decide` on the finite partition data. For `verifyPackedAnchor_sound`, the signed-incidence support and rank-nullity theorems, and `centered_capacity_sdiff`, Lean reports only `propext`, `Classical.choice`, and `Quot.sound`. The unconditional declarations `exact13` and `exact14` are still pending, so there is no axiom audit of those declarations yet.

## AI disclosure

ChatGPT GPT-6.2 assisted with mathematical arguments, computational searches, certificate development, Lean formalization, and documentation.
