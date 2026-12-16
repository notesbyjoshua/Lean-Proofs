# Rooted slot packing

The packing uses all rooted APs with at least three points and a private defective triple through the center for each rooted non-AP.

- [DefectiveCharges.lean](DefectiveCharges.lean) chooses one private pair per rooted non-AP. The pairs are distinct, and no rooted AP can contain the pair together with the center.
- [Windows.lean](Windows.lean) maps the disjoint catalogue of primitive pairs to the noncentral ground. The gcd of the two ground offsets recovers the step, so the map is injective across steps as well as within a step.
- [Packing.lean](Packing.lean) counts the union of the private pairs and the window pairs. A private pair inside its window must straddle the center. Its normalized endpoints share the step's rectangle with the AP cells, and privacy makes these two uses disjoint. This gives the rooted-window loss from admissibility alone.

The deficit theorem in Packing.lean takes the avoider and exception budgets at the chosen center. The refined exact-value theorem still needs these budgets to be derived for every putative counterexample.

## Replay

Build the [sieve dependencies](../RefinedSieveLean/README.md#replay) in a temporary build directory and reuse it here.

~~~sh
mkdir -p "$audit_tmp/Nonstarred/RootedPackingLean" "$audit_tmp/Nonstarred/CenterCountsLean"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in RootedPackingLean/Windows RootedPackingLean/DefectiveCharges     RootedPackingLean/Packing CenterCountsLean/GapCore CenterCountsLean/EndpointDeletion \
    CenterCountsLean/PairDeletion; do
    lean -o "$1/Nonstarred/$module.olean" "Nonstarred/$module.lean"
  done
' audit "$audit_tmp"
~~~
