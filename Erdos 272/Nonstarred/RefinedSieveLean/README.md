# Rooted window sieve

[RefinedBound.lean](RefinedBound.lean) proves equation (33) for every signed window with (l) negative and (r) positive offsets. The counted pairs are strictly ordered pairs of nonzero offsets with coprime absolute values, so each unordered pair is represented once.

- [Window.lean](Window.lean) counts the multiples of (j) exactly as (lfloor l/j
floor+lfloor r/j
floor) and proves the floor error.
- [Inclusion.lean](Inclusion.lean) proves finite inclusion-exclusion via products of indicators and proves that a product of distinct primes divides a number exactly when each of those primes divides it.
- [SmallPrimes.lean](SmallPrimes.lean) applies the identity to ordered pairs and controls the rounding loss of the positive terms.
- [Primitive.lean](Primitive.lean) bounds the union of pairs with a common prime above 47 using the verified reciprocal-square tail. Swapping coordinates and counting the two possible diagonal entries gives the unordered count.
- [RootedExtents.lean](RootedExtents.lean) constructs the extents of actual rooted APs of length at least three. Admissibility gives the total span bound and the upper AP count.
- [RootedBudget.lean](RootedBudget.lean) checks the split into rooted pairs, APs of length at least three, and non-APs, and uses the sieve to turn slot packing into the window loss.
- [SlotGeometry.lean](SlotGeometry.lean) rules out a defective charge on either same-side part of an attained window.

The [rooted packing proof](../RootedPackingLean/README.md) discharges the slot hypothesis. The controlled-center deficit uses the remaining exception and mixed avoider budgets.

## Replay

Build the [near-star](../NearStarLean/README.md) and [refined-tail](../RefinedTailLean/README.md) dependencies first. Reuse the temporary build directory from those instructions.

~~~sh
mkdir -p "$audit_tmp/Nonstarred/RefinedSieveLean" "$audit_tmp/Nonstarred/RefinedCountingLean"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in RefinedSieveLean/Window RefinedSieveLean/Inclusion     RefinedSieveLean/SmallPrimes RefinedSieveLean/Primitive RefinedSieveLean/RefinedBound     RefinedSieveLean/RootedExtents RefinedSieveLean/RootedBudget RefinedSieveLean/SlotGeometry     RefinedCountingLean/PrimeObstruction RefinedCountingLean/OneSidedEndpoints     RefinedCountingLean/StraddlingParity RefinedCountingLean/WeightedMarks \
    RefinedCountingLean/HittingCatalogue RefinedSieveLean/Deficit; do
    lean -o "$1/Nonstarred/$module.olean" "Nonstarred/$module.lean"
  done
' audit "$audit_tmp"
~~~
