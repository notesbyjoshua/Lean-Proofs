# Lean status and theorem map

The project pins Lean and Mathlib v4.19.0. The local audit checked Basic, PrivateTriple, Counting, TotientTail, SharperCapacity, SharperNearStar, TransversalReduction, EndpointBounds and Gap. For the declarations whose axioms were printed, the only axioms reported were subsets of propext, Classical.choice and Quot.sound. The arithmetic capacity theorem was checked with both its finite and analytic components. ExactThree and lowerBound use the repository's nonstarred definition.

SetValidNonempty includes support in the ground, pairwise NonemptyAP and the exclusion of empty members. Admissible asks for an avoider at every natural number, including numbers outside the ground. Outside-ground obligations follow from any member and support containment, and hence exclude the empty family. For positive n this matches the manuscript convention that the intersection of the empty family is the ground. The exact n=3 and all-n lower bound have the required statements.

| Actual upper result | Precise target | Dependencies left to formalize |
| --- | --- | --- |
| Theorem 3.1 | For an admissible F on [n], if some c in [n] and h≥1 satisfy 3n+2≥10h and size(B)+h≥n for all B avoiding c, then size(F)≤choose(n,2)+1 | Rooted gap witness for each point, primitive-pair demand and supplies, actual windows, dyadic omissions, classification of avoiding AP intersections, interval core and reserved-pair injection, bridge from sharperCapacity to the actual rooted count |
| Theorem 1.2 | For n≥2^112, ExactValue n (choose(n,2)+1) | Near-star theorem, marked-gap estimates, divisor hitting catalogue, uniform gcd estimates, six mixed classes and deficit bound |
| Candidate Theorem 1.3 | For n≥1220000, same ExactValue | Near-star theorem, weighted marking, depth, prime obstruction and short-class count, refined mixed estimates, sieve and monotone rational envelopes |
| Theorem 12.2 | For nonstarred admissible F, no 7-AP in any member or no distinct intersection of size >5 implies real row independence of its pair incidences augmented by 1 | AP counts and diagonal equality, Gram decomposition, five-term elimination |
| Theorem 15.1 | Under maximum distinct intersection size 7, the matrix augmented by 1 and 7-AP incidence has full row rank | Signed Gram identity, feature annihilation, row-rank and column-space dimension bridge |

See the ledger and topological order for the full written dependencies. The unrestricted n=13/14 replay modules concern different theorems. None of these headline upper statements was checked end to end in Lean.

## Subsequent formalization

The [near-star geometry module](../NearStarLean/Geometry.lean) now supplies the pairwise interval and common core steps, plus the private-point and good-pair avoidance facts. The [tail closure module](../NearStarLean/TailClosure.lean) supplies the lower deficit comparison and the exact-value implication once the near-star cardinal bound and upper deficit estimate are proved. Both remaining inputs are theorem parameters. See [local reproduction](../NearStarLean/README.md).
