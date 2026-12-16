# Near-star formalization

Geometry.lean proves the interval geometry in Theorem 3.1 of the December 12 manuscript. Under the deficit hypothesis and with at least three avoiders, it bounds the size of a triple intersection, limits AP steps to one and two, excludes step two by a parity count, and applies finite interval Helly to get a nonempty interval core. The wrapper admissible_nearStar_core uses the project's actual Admissible definition. The file also proves that points outside the interval component through a core point are private among the avoiders, and that some avoider misses both prescribed points below the center when the core is above it. The latter supplies the required avoider for a positive-line good-pair charge once the relevant windows have been formalized.

TailClosure.lean proves the last deficit comparison at the refined cutoff. For n at least 1,220,000 and k<n, a failure of the near-star inequality implies that choose(n-1-k,2) exceeds .04499 times n squared. The refined upper estimate of .04464 times n squared therefore implies the near-star hypothesis. The closure theorem takes the near-star cardinal theorem and this upper deficit estimate as explicit hypotheses and derives the exact value, using the existing kernel-checked lower construction.

RootedWitness.lean proves the consecutive-gap witness lemma and constructs a private forbidden pair charge for every rooted non-AP in the chosen subfamily. RootedBudget.lean checks that these charges are distinct and the corresponding rooted triples are forbidden. It also checks the actual finite injection of rooted pairs and triples into their remaining slots. Its count leaves one numerical premise: the number of larger rooted members is bounded by the forbidden pair supply plus the allowed surplus.

PrimitiveSupply.lean supplies the explicit unit-step assignments for thin rooted AP lines. Reserved.lean proves the count of actual and assigned endpoint intervals by injecting unreserved positions into endpoint sums. It also proves that each reserve represents a distinct noncentral pair whose rooted triple misses an actual avoider. Exceptional.lean proves that a minimum-gap defective pair yields a missing interval. The proof takes the first intermediate point and combines two AP hulls to rule out membership of the corresponding interval. The reservation module also combines these counting budgets into the cardinal bound given the full reserve capacity and omission inequalities.

RefinedDeficit.lean derives the manuscript's equation (34) from the window-loss, hitting-set, and AP count estimates with the actual rooted/avoider split. It then combines the avoider budget and normalized scalar inequality to obtain the .04464 upper deficit ratio used in TailClosure.lean. The hitting-slot count is verified for an injective private charge assignment with a given number of exceptions. The construction of that assignment with the prime exception bound, the rooted window loss, and the numerical uniformity still need proofs in Lean.

ThickSupply.lean counts the one-sided primitive bad slots exactly through the totient sum, counts the mixed cells against the coprime supply and the noncoprime rectangle, and proves defect one. It proves that a line with surplus has the three actual interval cells. LineWindows.lean checks the realization of rooted APs as scaled cells, transfers the five-cell to the ground, and sums the local budgets.

FewAvoiders.lean counts omissions along doubling edges. At equality, every omitted sign lies over both an initial point and a doubled point, and every edge equation is tight. Strong induction reconstructs the unique minimum omission set. WindowOmissions.lean proves the quota from a genuine five-point family member and transfers the signed count back to the actual avoiders. LineWindows.lean closes the few-avoider case given the rooted catalogue allocations.

LineReserve.lean verifies the thin-line capacity and derives the thick-line capacity from the actual reserve endpoint and length constraints. ReserveGeometry.lean proves that a reserved pair supplied by a rooted progression cannot lie in consecutive normalized slots. GoodCharges.lean constructs distinct forbidden good pairs for positive lines when the common core lies above the center. ReserveGeometry.lean closes the many-avoider case given the global catalogue and fringe budgets.

The full cardinal near-star theorem is now kernel checked in Reflection.lean as nearStar_bound. It uses the actual Admissible definition and hypotheses from Theorem 3.1. GlobalCatalogue.lean builds all rooted AP demands and primitive pair charges, separates steps by the gcd of their scaled offsets, and closes the case of at most three avoiders. Fringe.lean builds the interval box and disjoint private point and fringe budgets. ExceptionalCatalogue.lean selects minimal defective positions and injects exceptional owners into missing intervals. GlobalReserve.lean proves that the intersection of the reserve and primitive catalogues accounts for precisely the reserved slots used in the step capacities. NearStar.lean combines these with the disjoint good and private pair charges. Reflection.lean preserves size, admissibility, and avoider deficits, allowing the core on either side of the center.

RefinedTail.lean supplies the proved near-star theorem to the tail closure. The resulting theorem still assumes the refined deficit estimate at a selected center. It also checks the finite-prime arithmetic and the scalar deduction and summation of the window loss from their explicit sieve and counting hypotheses.

From the Lake project, with the existing Optional.SetStatement dependency built:

~~~sh
audit_tmp=$(mktemp -d)
mkdir -p "$audit_tmp/Nonstarred/InducedPaths" "$audit_tmp/Nonstarred/NearStarLean"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in Basic SharperNearStar PrivateTriple InducedPaths/Gap Counting TotientTail SharperCapacity \
    NearStarLean/RootedBudget NearStarLean/Reserved NearStarLean/PrimitiveSupply NearStarLean/Geometry \
    NearStarLean/ThickSupply NearStarLean/FewAvoiders NearStarLean/WindowOmissions NearStarLean/LineWindows \
    NearStarLean/LineReserve NearStarLean/RootedWitness NearStarLean/Exceptional NearStarLean/GoodCharges \
    NearStarLean/ReserveGeometry NearStarLean/GlobalCatalogue NearStarLean/Fringe \
    NearStarLean/ExceptionalCatalogue NearStarLean/GlobalReserve NearStarLean/NearStar \
    NearStarLean/Reflection NearStarLean/RefinedDeficit NearStarLean/TailClosure; do
    lean -o "$1/Nonstarred/$module.olean" "Nonstarred/$module.lean"
  done
  lean Nonstarred/NearStarLean/RefinedTail.lean
' audit "$audit_tmp"
~~~

The reported axiom lists for the new public results are subsets of propext, Classical.choice, and Quot.sound. The sources use no placeholders, custom axioms, or native decision certificates.
