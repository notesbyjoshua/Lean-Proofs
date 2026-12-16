# One-sided allocations and longest AP cores

This continuation works with the actual admissible family and retains the exception hypothesis from the mixed-avoidance argument. See the [preceding mixed-family audit](../MixedAvoiderLean/AUDIT.md) for the target inequalities and their constants.

## One-sided counts

- [PrivateCatalogue.lean](PrivateCatalogue.lean) constructs the priority-minimal ordered witness pair for each retained rooted non-AP. It proves injectivity and exclusion from rooted AP slots. [DeleteEndpointPairs.lean](DeleteEndpointPairs.lean) bounds the set of members with any defective pair using either deleted endpoint by $2n$.
- [OutsidePriority.lean](OutsidePriority.lean) proves Class 1 from the closest noncentral point and the priority rule. [ShorterCrossPair.lean](ShorterCrossPair.lean) proves the local Class 2 exclusion for an AP restriction with three or more points.
- [ClassTwoEndpoints.lean](ClassTwoEndpoints.lean) verifies the two endpoint exclusions for the paired starts. [ClassTwoGrouping.lean](ClassTwoGrouping.lean) verifies the three-list slot count and the shifted-sum budget $qx+4n$. Building the ordered list of actual avoider starts and assigning all the actual members to these lists remains a separate step.
- [CrossSlots.lean](CrossSlots.lean) verifies the actual endpoint rectangle bound at a fixed step for Class 3, the direct Class 4 count, and the joint Class 5 slots. [ClassThreeSum.lean](ClassThreeSum.lean) takes the resulting step sum.
- [MobiusRectangle.lean](MobiusRectangle.lean) proves the exact finite formula for ordered pairs of a given gcd. [MobiusDensity.lean](MobiusDensity.lean) derives the infinite density from Mathlib's inverse L-series identity and gives the common-cutoff upper bound. [OffsetRectangles.lean](OffsetRectangles.lean) applies the exact interval residue count to absolute offsets, combines up to two intervals per coordinate, and justifies the factor of one half for the ordered internal rectangle.
- [ClassSixRegions.lean](ClassSixRegions.lean) excludes same-side witness pairs on the initial strip and partitions the remaining pairs. [ClassSixAllocation.lean](ClassSixAllocation.lean) combines that partition with disjoint AP and witness use in the initial endpoint rectangle. [ClassSixRectangles.lean](ClassSixRectangles.lean) supplies the gcd estimates for the three other rectangles. [ClassSixBound.lean](ClassSixBound.lean) combines these with the joint slots and the common-cutoff rounding to prove the refined per-step Class 6 bound when the step has a rooted AP ending in the initial strip.

## Correction to the written weighted-gap argument

A literal longest run of equal consecutive gaps in the member cannot justify the private-witness lower bound. In the member $\{1,3,5,6,7,9,11,13\}$ the longest run of equal consecutive gaps uses four points. Yet the gap $(1,3)$ has only the private extension at $6$. The odd points form a seven-point AP subset whose middle step is interrupted in the member by $6$. Lean verifies the single-witness calculation in [ConsecutiveRunExample.lean](ConsecutiveRunExample.lean).

Use a longest AP subset of the member as the core. The kernel-checked [longest core lemmas](LongestCore.lean) give both cases of the repair. If all longest cores leave at least $h+1$ outside points, the gap core of every consecutive gap leaves at least $h+1$ outside points and gives the required private witnesses. If a longest core leaves at most $h$ outside points, each outside point can spoil at most one of the core's gaps. Thus a member with more than $t$ points has at least $t-2h$ usable gaps in that core. Every outside point is a defective extension of every usable gap. A nondefective extension would put that point in the gap core, which already contains the longest core.

[DeepGapMarks.lean](DeepGapMarks.lean) builds disjoint private marked-triple catalogues from the ordered members. [GapWeightSupply.lean](GapWeightSupply.lean) proves the triangular supply bound and the weighted deep-member estimate (18) with the repaired hypothesis. For the complementary case, [CoreOutsideDepth.lean](CoreOutsideDepth.lean) proves $M_zL\le n$ for the number $M_z$ of members using a fixed point outside their chosen core. It also gives the sharper within-residue bound of $n/d$ available starts. [CoreOverlap.lean](CoreOverlap.lean) proves the shared-segment obstruction for the core depth argument, including the case where the shared outside point lies on the same lattice. [CoreInsideDepth.lean](CoreInsideDepth.lean) obtains the $2n$ depth bound. The [disjoint-core count](DisjointCorePairs.lean), [complementary lower counts](IntersectingCorePairs.lean), and [step estimate](SelectedCoreBound.lean) give the selected-core bound (20).

[LargeMember105.lean](LargeMember105.lean) selects the cores, partitions them by step from 1 to 12, and combines (18) and (20) to prove (30) for actual admissible families. If every avoider at a center has more than $n/12$ points, the non-AP avoiders automatically satisfy the $105n$ budget. The same file passes the result to the straddling theorem, which still takes the bounded hitting exceptions as a hypothesis.

The [one-sided assembly continuation](../OneSidedAssemblyLean/README.md) supplies the common catalogue of retained APs, actual Class 2 grouping, the Class 6 case with no retained rooted AP on a step, and the assembled (31) and (32).

## Replay

Build the dependencies in [the mixed-family replay](../MixedAvoiderLean/README.md#replay) and reuse its temporary build directory from the `Erdos 272` Lake root. Use Lean 4.19.0 as pinned by the project.

~~~sh
mkdir -p "$audit_tmp/Nonstarred/OneSidedAllocationLean" "$audit_tmp/Nonstarred/EndpointAnchors"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  lean -o "$1/Nonstarred/EndpointAnchors/EndpointBounds.olean" Nonstarred/EndpointAnchors/EndpointBounds.lean
  for module in PrivateCatalogue DeleteEndpointPairs OutsidePriority ShorterCrossPair \
    ClassTwoEndpoints ClassTwoGrouping CrossSlots MobiusRectangle MobiusDensity \
    RectangleError OffsetRectangles ClassSixRectangles ClassSixRegions ClassSixJointSlots \
    ClassSixAllocation ClassSixBound UsableCoreGaps LongestCore ConsecutiveRunExample DeepGapMarks \
    GapWeightSupply CoreOutsideDepth CoreDepthObstruction CoreOverlap CoreInsideDepth CoreResidueCount \
    DisjointCorePairs IntersectingCorePairs SelectedCoreBound LargeMemberSplit LargeMember105 ClassThreeSum; do
    lean -o "$1/Nonstarred/OneSidedAllocationLean/$module.olean" "Nonstarred/OneSidedAllocationLean/$module.lean"
  done
' audit "$audit_tmp"
~~~
