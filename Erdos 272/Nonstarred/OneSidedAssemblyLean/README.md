# One-sided assembly and center counts

[ClassTwoActual.lean](ClassTwoActual.lean) groups the actual projected endpoint fibres and bounds their unused starts. [ClassSixEmpty.lean](ClassSixEmpty.lean) covers the gcd rectangles at steps with no retained rooted AP. [ClassSixActual.lean](ClassSixActual.lean) combines the two per-step cases.

[APCatalogue.lean](APCatalogue.lean) obtains both endpoints from actual avoiders. [RetainedAPs.lean](RetainedAPs.lean) and [RetainedWitnesses.lean](RetainedWitnesses.lean) construct the catalogues used by the six classes. [CatalogueSum.lean](CatalogueSum.lean) applies the classes to the actual retained families, includes the deleted and exceptional members, and derives (31) and (32) using [MixedSum.lean](MixedSum.lean). [MixedAvoiderActual.lean](MixedAvoiderActual.lean) assembles the right-sided, reflected left-sided, straddling, and no-AP cases.

[ExceptionCatalogue.lean](ExceptionCatalogue.lean) constructs the exceptional subfamily for any avoider and separately bounds all owners of exceptional triples, as required by (25). Each missed member gives a private defective triple of one of the two signed shapes in [ExceptionShapes.lean](ExceptionShapes.lean). [ExceptionCounting.lean](ExceptionCounting.lean) counts both shapes. [PrimeReciprocal.lean](PrimeReciprocal.lean) proves the manuscript's reciprocal-prime estimate for size caps at least 120, which suffices for the cutoff. It computes the rational contribution through 90 and bounds the eight progressions modulo 30 above 90 by a telescoping logarithmic inequality.

[CenterHitting.lean](CenterHitting.lean) derives the $n(|B|+e_t)$ bound in (24) from the exception catalogue and injective private pairs. [CenterDensity.lean](CenterDensity.lean) proves (26) by counting nonsingleton APs by step and endpoint. [CenterSizeBand.lean](CenterSizeBand.lean) selects actual longest cores in a size band and proves the sum of the per-step bounds in (20). [CenterBandBound.lean](CenterBandBound.lean) gives the logarithmic estimate (21). [TailFromCenter.lean](TailFromCenter.lean) connects the mixed count and exceptions to rooted packing and near-star. Center selection supplies a center at which every avoider has more than $n/12$ points.

[Center selection audit](CENTER_AUDIT.md) records the band summation and the small-family decomposition, including the stronger exceptional-set filter needed for (25). [CappedHarmonic.lean](CappedHarmonic.lean) supplies the kernel-checked capped reciprocal inequality used in the band summation. [CenterDeepBudget.lean](CenterDeepBudget.lean) proves the deep-member contribution \(10n^3/t^3\).

[CenterLarge.lean](CenterLarge.lean) proves the full geometric band bound (22). [CenterShortAssembly.lean](CenterShortAssembly.lean) combines the private outside-point charge and shallow core count. [CenterAnchor.lean](CenterAnchor.lean) constructs the required anchored cores, proves (25), and closes center selection using the analytic comparisons in [CenterMargins.lean](CenterMargins.lean).

For replay, use the repository's Lean 4.19.0 and Mathlib environment. Compile project imports in dependency order with `lake env lean -o <build-path>/<module>.olean <module>.lean`, with the build path on `LEAN_PATH`. The exact-value theorem is `Erdos272.Nonstarred.exact_refined_tail`. Its printed dependencies are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

After replaying the [one-sided allocation](../OneSidedAllocationLean/README.md#replay) and [rooted packing](../RootedPackingLean/README.md) dependencies, use the same `audit_tmp` directory from the Lake root.

~~~sh
mkdir -p "$audit_tmp/Nonstarred/OneSidedAssemblyLean"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in ClassTwoActual ClassSixEmpty ClassSixActual APCatalogue RetainedAPs \
    RetainedWitnesses MixedSum CatalogueSum ReflectWitnesses MixedAvoiderActual \
    PrimeWitnessGeometry ExceptionGeometry ExceptionShapes ExceptionOwners \
    ExceptionCounting PrimeReciprocal ExceptionCatalogue CenterHitting CenterDensity \
    CenterSizeBand CappedHarmonic CenterBandBound CenterDeepBudget TailFromCenter \
    CenterLarge CenterResidue CenterShortSum CenterShortShallow CenterShortCharges \
    CenterMargins CenterShortReduction CenterShortAssembly \
    CenterAnchorDivisors CenterLatticeLongest CenterAnchor; do
    lean -o "$1/Nonstarred/OneSidedAssemblyLean/$module.olean" \
      "Nonstarred/OneSidedAssemblyLean/$module.lean"
  done
' audit "$audit_tmp"
~~~
