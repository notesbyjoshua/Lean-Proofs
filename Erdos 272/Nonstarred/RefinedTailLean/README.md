# Refined deficit formalization

The written [December 12 audit](../Audit/AUDIT.md) establishes the cutoff (n\ge1{,}220{,}000). The Lean theorem [refined_tail_of_deficit](../NearStarLean/RefinedTail.lean) invokes the proved near-star theorem and still takes existence of a center satisfying the upper deficit estimate as a hypothesis.

| File | Checked result | Hypotheses still to derive |
| --- | --- | --- |
| [CenterSelection.lean](CenterSelection.lean) | Anchor incidence, the short-family contradiction, and both concentration bootstrap steps on actual admissible families | Weighted large-member bounds (22), prime-exception hitting bound (24), short-family bound (25), and the numerical margins for the chosen parameters |
| [EndpointCount.lean](EndpointCount.lean) | Step at most 12 for large APs and the rounded endpoint rectangle count, summed exactly over 12 steps | Show all one-sided avoiding AP endpoints lie in the required two ranges |
| [Mixed.lean](Mixed.lean) | One-sided quadratic and weighted product loss, deduction of the avoider budget (32), and the scalar inequalities excluding the straddling cases | Complete the six-class allocation, prove its gcd and endpoint errors, prove the geometric counts for the straddling cases, and establish the 105n non-AP avoider bound (30) |
| [MixedSlots.lean](MixedSlots.lean) | Step-one rooted intervals and defective witnesses cannot use the same endpoints, and the three Class 2 endpoint ranges imply their joint budget | Derive those Class 2 ranges and all class assignments from the chosen witnesses |
| [PrimeTail.lean](PrimeTail.lean) | Exact reciprocal-square upper bound for any finite family of primes above 47 | Apply the prime bound in the primitive-pair window sieve, including inclusion-exclusion and the rounded lattice counts |
| [Uniform.lean](Uniform.lean) | Logarithmic error inequalities for all real (n\ge1{,}220{,}000), including the normalized .04464 estimate and the strict straddling margin | Obtain the stated error envelopes from the combinatorial counts |
| [Assemble.lean](Assemble.lean) | Harmonic bound on total window span from per-step spans, summed window loss, and equation (34) through the final deficit comparison at a controlled center | Construct the actual window catalogue and obtain all the rooted counting hypotheses and the avoider budget at the selected center |

The uniform numerical proof uses (s=\sqrt{n/1{,}220{,}000}) and (\log s\le s-1). This allows a single rational calculation at the cutoff to control the logarithmic errors uniformly.

## Replay

Build the dependencies with the command in the [near-star README](../NearStarLean/README.md). Then run this from the same Lake project using the same temporary build directory.

~~~sh
mkdir -p "$audit_tmp/Nonstarred/RefinedTailLean"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  lean -o "$1/Nonstarred/NearStarLean/RefinedTail.olean" Nonstarred/NearStarLean/RefinedTail.lean
  for module in Uniform CenterSelection EndpointCount Mixed MixedSlots PrimeTail Assemble; do
    lean -o "$1/Nonstarred/RefinedTailLean/$module.olean" "Nonstarred/RefinedTailLean/$module.lean"
  done
' audit "$audit_tmp"
~~~

The public results reported by the axiom audit use only Lean's standard propext, Classical.choice, and Quot.sound. The concentration, mixed counting, and window premises in the remaining bridges are explicit theorem hypotheses.
