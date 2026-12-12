# Near-star formalization

Geometry.lean proves the interval geometry in Theorem 3.1 of the December 12 manuscript. Under the deficit hypothesis and with at least three avoiders, it bounds the size of a triple intersection, limits AP steps to one and two, excludes step two by a parity count, and applies finite interval Helly to get a nonempty interval core. The wrapper admissible_nearStar_core uses the project's actual Admissible definition. The file also proves that points outside the interval component through a core point are private among the avoiders, and that some avoider misses both prescribed points below the center when the core is above it. The latter supplies the required avoider for a positive-line good-pair charge once the relevant windows have been formalized.

TailClosure.lean proves the last deficit comparison at the refined cutoff. For n at least 1,220,000 and k<n, a failure of the near-star inequality implies that choose(n-1-k,2) exceeds .04499 times n squared. The refined upper estimate of .04464 times n squared therefore implies the near-star hypothesis. The closure theorem takes the near-star cardinal theorem and this upper deficit estimate as explicit hypotheses and derives the exact value, using the existing kernel-checked lower construction.

The near-star cardinal bound still requires the rooted primitive-pair budget, few-avoider counting, and the reserved-pair and exceptional-member injections. The refined tail also still needs the center selection, mixed-family counts, and upper deficit estimate in Lean. See [the audit dependency map](../Audit/LEAN_OBLIGATIONS.md).

From the Lake project, with the existing Optional.SetStatement dependency built:

~~~sh
audit_tmp=$(mktemp -d)
mkdir "$audit_tmp/Nonstarred"
lake env bash -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in Basic SharperNearStar; do
    lean -o "$1/Nonstarred/$module.olean" "Nonstarred/$module.lean"
  done
  lean Nonstarred/NearStarLean/Geometry.lean
  lean Nonstarred/NearStarLean/TailClosure.lean
' audit "$audit_tmp"
~~~

The reported axiom lists for the new public results are subsets of propext, Classical.choice, and Quot.sound. The sources use no placeholders, custom axioms, or native decision certificates.
