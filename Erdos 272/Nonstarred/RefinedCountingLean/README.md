# Counting lemmas for the refined tail

[PrimeObstruction.lean](PrimeObstruction.lean) proves the divisor lemma in §8.3 for any upward-closed family of divisors of a positive integer. The proof selects a maximal missing divisor and uses prime exponents to obtain the two distinct prime factors and the divisibility of their joint extension. The private-witness catalogue and the exception counts in (23)–(25) remain separate obligations.

[OneSidedEndpoints.lean](OneSidedEndpoints.lean) derives the AP avoider endpoint rectangle from admissibility and the existence of a right-sided AP avoider. The bound permits other AP avoiders to straddle the center. With minimum avoider size above n/12 it applies the twelve-step count. The six-class mixed allocation and the non-AP avoider bound remain open.

[StraddlingParity.lean](StraddlingParity.lean) verifies both parity exclusions for a step-two straddling avoider. No rooted step-two AP can meet it, and each pair that hits it has odd absolute gcd of its offsets from the center. The remaining gcd and endpoint estimates are needed to obtain the full straddling count.

[HittingCatalogue.lean](HittingCatalogue.lean) turns actual defective triples outside an exception set into an injective pair charge that hits the given avoider. The size and coverage of that exception set are explicit inputs.

[WeightedMarks.lean](WeightedMarks.lean) proves the lower gap-weight estimate and the global weight bound from disjoint mark catalogues. The construction of the private marks, core depth, and band sums remain to be formalized.

See the [sieve replay](../RefinedSieveLean/README.md#replay) for build commands.
