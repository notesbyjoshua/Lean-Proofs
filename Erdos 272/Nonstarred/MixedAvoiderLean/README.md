# Refined mixed-family bounds

The [written audit](AUDIT.md) reconstructs the large non-AP count (30), the two straddling arguments, the six one-sided allocations, and the deduction of (32). It uses the manuscript's earlier large-member and private-witness estimates as inputs. The alternate parity argument uses just the actual unit window and odd-step AP counts.

- [FamilyCover.lean](FamilyCover.lean) excludes the straddling case with a step at least three, for an actual admissible family, given the exception catalogue and the $105n$ non-AP avoider budget.
- [ParityStraddling.lean](ParityStraddling.lean) excludes the all-step-two straddling case under the same budgets. It counts odd-step APs by telescoping and uses the actual unit window. The combined theorem handles both straddling cases and the case with no AP avoiders.
- [OneSidedActual.lean](OneSidedActual.lean) checks the handoff from the one-sided allocation to the actual avoider bound (32), including the normalized reciprocal-square weights and the endpoint rectangle. Its hypotheses still include the allocation inequality, the minimum avoider size, and the $105n$ bound. [ClassSix.lean](ClassSix.lean) checks the shared-cutoff scalar rounding calculation. [RoundingSum.lean](RoundingSum.lean) sums the harmonic error over the steps using a telescoping logarithmic bound. The rectangle catalogues and joint slot allocation for the six classes remain open in Lean.
- [LargeCrooked.lean](LargeCrooked.lean) checks the numerical deduction of $105n$ from the weighted gap count and selected core estimates. Those combinatorial estimates and the construction of the bounded exception catalogue remain obligations.
- [OneSided.lean](OneSided.lean) also handles the case with no AP avoiders from the $105n$ bound alone.

## Replay

The main declarations were checked with Lean 4.19.0. Their transitive axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

Build the [rooted packing and counting dependencies](../RootedPackingLean/README.md#replay), then reuse the same temporary build directory from the `Erdos 272` Lake root.

~~~sh
mkdir -p "$audit_tmp/Nonstarred/MixedAvoiderLean"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  lean -o "$1/Nonstarred/TransversalReduction.olean" Nonstarred/TransversalReduction.lean
  for module in OutsidePairs ProgressionCount UnitWindow UnitResidues HigherSteps \
    Assembly LargeCrooked ClassSix Weights OneSided UnitStraddling FamilyCover \
    StepTwo ParityStraddling OneSidedActual RoundingSum; do
    lean -o "$1/Nonstarred/MixedAvoiderLean/$module.olean" "Nonstarred/MixedAvoiderLean/$module.lean"
  done
' audit "$audit_tmp"
~~~
