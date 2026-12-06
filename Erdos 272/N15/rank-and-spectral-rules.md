# Rank and spectral pruning in the n = 15 checker

The mode-22 search uses full row rank of the positive incidence matrix for a hypothetical admissible completion of cardinality at least 110. Lean proves that premise for inclusion-maximal nonstarred families avoiding the exceptional and forced-nine anchor configurations. Both active mode-22 implementations clear their `exceptions` list, so the rank calculation omits the exceptional columns defined elsewhere in those files.

## Signed incidence

For a nonempty mask $A$, let $g(A)$ be its number of contained positive features minus its number of contained negative features. The positive features are the empty set and the APs of lengths $2,7,11,15$. The negative features are the APs of lengths $1,3,4,6,8,12,14$. For an admissible family $\mathcal F$, let $P$ and $Q$ have the corresponding incidence rows. The entries of $PP^\mathsf{T}-QQ^\mathsf{T}$ are $g(A\cap B)$. The off-diagonal entries vanish, so

$$
PP^\mathsf{T}=D+QQ^\mathsf{T},\qquad D=\operatorname{diag}(g(A):A\in\mathcal F).
$$

`Kernel.lean` checks $g(A)\ge 0$ for all 32,767 nonempty masks, with equality exactly for APs, and proves that the kernel of $P^\mathsf{T}$ is supported on APs. On an exact core mask, every omitted positive feature is zero on the candidate pool. This holds for an unlisted seven-term AP by the exact-mask constraint. The checker retains any positive feature of length 11 or 15 that occurs in at least one candidate.

## Low-core support classification

When at most three seven-term APs are covered, a dependence for a family of size at least 110 has a nonzero coefficient on a five- or nine-term AP. The support scan starts with the masks of those possible AP members. Its include-or-exclude recursion keeps every support that could occur in a valid family with no anchors. The test uses compatibility, the core bound, and the fact that a nonstarred valid family has no singleton.

For each support, the coordinate equations force every feature that receives a unique nonzero contribution. Maximality then supplies more AP members. For a known AP member, the scan enumerates the AP traces that a family member can have on it and checks their compatibility with the known rows it contains. An AP subset of that member belongs to the family if it meets every feasible trace. This gives a membership proof for each added row. The terminal check rules out every nonempty support under the two anchor exclusions.

## Full AP coordinates

`Coordinates.lean` turns the signed five- and nine-term row identities into cancellation equations on the feature basis. Each term of an identity belongs to the feature basis. If only one nonzero AP coefficient contributes to a feature coordinate, cancellation forces that feature to be a member of the family.

`LongRows.lean` also constructs and checks the ten- and thirteen-term profiles. Together these profiles give coordinate cancellation for every AP of length up to 15. The extra identities let us investigate dependencies in the high-core branch. `RankObstruction.lean` verifies a concrete inclusion-maximal family of size 49 covering eight seven-term APs. It is nonstarred and avoids both anchor types, yet its positive incidence matrix has a nonzero row dependence. The coefficients are $+1$ on masks 1365, 4094, 5460 and 8191, and $-1$ on masks 1364, 4095, 5461 and 8190. This is a counterexample to deriving high-core full row rank from the structural hypotheses alone. Its AP footprint is one of the nine checked size obstructions.

## Full row rank at size 110

Suppose the positive rows admit a nonzero dependence. The signed kernel shows that all non-AP coefficients vanish, and the full AP coordinates then show that at least one nonzero coefficient belongs to an AP of length 5, 9, 10 or 13. The support scan checks these possible nonbasis supports, retaining any branch that can still represent such a dependence. If a basis coordinate has exactly one contributor and the remaining support choices cannot contribute to it, the coordinate cancellation forces that basis set into the family. The scan then uses compatibility and maximality to infer more members.

The checked catalogue consists of nine AP patterns that cover every surviving support. All nine capacity certificates use a point avoided by some family member, as required by nonstarredness. In each compatible avoider branch, the certificate bounds the family size by independent classes in the compatibility graph, with further membership splits where needed. Lean checks all 5,345 coloring leaves and 47 binary splits through the packed checker. Every catalogue pattern therefore forces fewer than 110 members.

`fullRowRank110` concludes injectivity of the positive row-combination map. `fullRowRank110_omit_zero_columns` also permits dropping positive features whose columns vanish on the family, as they do when absent from every candidate in a replay pool. The rank theorem and the conditional spectral arguments below address distinct parts of verifier soundness. [Full-rank theorem](SizedRank.lean) · [Certificate format](rank-capacity/README.md)

## Conditional soundness of the spectral inequalities

Assume $P$ has full row rank $r=|\mathcal F|\ge110$, and use $c$ for its number of columns after omitting the checker's dummy zero column. Put $H=PP^\mathsf{T}$ and $L=P^\mathsf{T}H^{-1}P$. Then $L$ is the orthogonal projection onto the row space of $P$ and $I-L$ has trace $c-r\le c-110$. For any column direction $u$ with $(Pu)_A=0$ on the AP members, the variational formula gives

$$
\begin{aligned}
u^\mathsf{T}Lu
&=\max_z \bigl(2z^\mathsf{T}Pu-z^\mathsf{T}Hz\bigr)\\
&\le \max_z \bigl(2z^\mathsf{T}Pu-z^\mathsf{T}Dz\bigr)
 = \sum_{A\,\text{non-AP}}\frac{(Pu)_A^2}{g(A)}.
\end{aligned}
$$

The last equality follows by completing the square in each non-AP coordinate. The AP coordinates contribute zero by the condition on $u$. For a coordinate vector or a difference of two coordinate vectors, $(Pu)_A^2$ is 1 on its incidence support and 0 elsewhere. The checker rounds $65536/g(A)$ up, then sums the largest eligible weight in each independent color class to bound the right-hand side. At the root, when testing membership of a candidate $v$, eligibility is restricted to $v$ and its neighbors. The checker assigns zero deficit whenever an eligible AP could distinguish the direction.

A singleton coordinate uses the raw threshold $65536$. A pair contrast $e_i-e_j$ uses $2\cdot65536$, and its raw deficit must be divided by 2 to bound the deficit of the normalized direction. For three coordinates, the three pair contrasts satisfy $\sum_{i<j}(e_i-e_j)(e_i-e_j)^\mathsf{T}=3\Pi$, where $\Pi$ is the projection onto their two-dimensional zero-sum subspace. Dividing the sum of the three raw deficits by 3 therefore gives a lower bound on the trace on that subspace. The checker rounds these divisions down. The singleton, pair, and triangle blocks selected at a root use disjoint coordinates, so their subspaces are orthogonal. Their deficits sum to a lower bound on the total trace of $I-L$. An excess over $c-110$ rules out a completion containing $v$ under the full-rank premise.

The same trace bound justifies the sum of singleton deficits checked at `F` leaves. When $c=110$, the trace budget is zero, so a single positive deficit along a core-core contrast also suffices. In both cases the upper bound on weight includes the already selected members.

## Square incidence matrices with four cores

An exact four-core family omits every positive feature of length 11 or 15, since each contains at least five seven-term APs. Its remaining positive columns consist of the empty feature, the 105 pairs, and its four covered cores. Full row rank for 110 or more members forces a square matrix.

Lean proves the bound in this case without constructing a projection or inverting a Gram matrix. Given a column direction \(u\), solve \(P^\mathsf{T}z=u\) by surjectivity. Then \(z^\mathsf{T}Pu=\|u\|^2\) and the signed Gram identity gives \(\sum_a g(a)z_a^2\le\|u\|^2\). Completing the square yields a per-row weight bound. A zero-kernel AP row contributes zero when its direction value vanishes and can be assigned the full \(\|u\|^2\) otherwise. Thus any integer column direction yields a linear necessary inequality in the member indicators, including directions distinguished by AP candidates. [Four-core theorem](FourCoreRank.lean) · [Computational experiments](cheap-certificates/README.md)

## Rank-deficit certificates

For a column direction in the span of the positive rows, take a preimage under the row-combination map and apply the same completion-of-squares inequality. If a proposed space of directions has a strict quadratic deficit on every nonzero combination, it intersects the positive row span trivially. Lean proves that its dimension is at most the dimension of the quotient by that row span, so a deficit certificate of dimension $d+1$ contradicts a budget of $d$. Exact entrywise bounds for the residual quadratic allow the two- and three-direction certificates to use leading minors. [Rank-deficit theorem](RankDeficit.lean) · [Comparison quadratic](RankDeficitEnergy.lean) · [Minor criteria](RankDeficitMinors.lean)

## Conditional soundness of the forest rule

The checker represents the positive matrix with one extra zero column. If $c$ denotes the number of actual columns as above, the augmented matrix has nullity at most $c+1-110$. The edge differences $e_i-e_j$ of a forest are independent, by eliminating a leaf at a time. They are also independent of the vector of the dummy zero column, since every combination of edge differences has coordinate sum zero. Therefore a forest with $c-110+1$ edges cannot have all its differences annihilated by the augmented positive matrix. If the selected rows annihilate all differences, a completion must contain a row in the union of their supports. This justifies the `z` branch and the `Z` leaf when that union is empty among the remaining candidates.
