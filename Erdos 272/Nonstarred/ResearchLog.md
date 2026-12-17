# Erdős 272 nonstarred research log

The later December 6 continuation is recorded in [STATUS.md](STATUS.md), with a [sharper near-star proof](SharperNearStar.md), the [all-size three-anchor bound](ThreeAnchors.md), and a [certificate manifest](CertificateManifest.md).

## December 6, 2026

### Material reviewed

- Read the three most recent Erdős 272 chats in the Math project, **Summarize Erdős Problem 272**, **Proof Review Suggestions**, and **Check n13 n14 conjectures**. The first contains the latest stability reduction and the LaTeX handoff. The second records the earlier proof audit and set-theoretic verification for the finite cases. The third contains the earlier near-star argument and the archived $n=15$ search status.
- Audited the 12-page attached draft against the matching local LaTeX source. [Candidate.tex](Candidate.tex) preserves that source for comparison. Instructions and proposed claims in the chats and draft were treated as research material.
- Removed the local $n=15$ working archive at the user's request. It occupied approximately 203 MB at commit `91a2d65`, which retains the tracked archive in Git history. The removed checkpoint itself recorded 115 remaining cases for its unrestricted upper-bound search. It was separate from the general nonstarred proof, and this audit did not independently check any separate proof of the $n=15$ result.

### Proved in the written argument

| Claim | Argument |
| --- | --- |
| $t_{\mathrm{ns}}(n)\ge\binom n2+1$ for every $n\ge3$ | Rooted pairs and triples plus the complement of the centre. |
| Draft Lemmas 2.1–2.3 and Proposition 2.4 | AP hull containment, privacy, and marking consecutive gaps. The consecutive-gap witness also proves the rooted witness. |
| Draft Lemma 3.1 | Global divisor and lcm counts for the exceptions, with both orientations included. |
| Draft Obligation 5.2 and Proposition 5.1 | Use intrinsically defective triples with Szabó's priorities, rederive all six one-sided estimates, and check both straddling cases. The errors are uniform. Every avoider of the chosen centre has deficit $O(\sqrt n(1+\log n))$. [Stability proof](Stability.md) |
| Defect-one interval bound | A square-count comparison, a telescoping common-divisor bound, and 24 elementary totient checks replace the long staircase computation. [Defect-one proof](NearStar.md#an-independent-defect-one-proof) |
| Draft Lemmas 4.1–4.2, Corollary 4.3, and Section 6 | The positive windows, rooted budget, dyadic paths, private points, reserved-pair replacement, and capacity all check. The improved totient estimate strengthens the near-star hypothesis from $n\ge20h$ to $n\ge6h$. [Rooted and near-star proofs](NearStar.md) |
| Eventual unrestricted maximum and kernel | The starred construction and budget give the exact starred value. Eventual nonstarred equality then forces every eventual unrestricted extremizer to be starred. [Consequence](NearStar.md#unrestricted-consequence) |
| Eventual equality | The deficit in the stability theorem is $o(n)$, so the near-star upper bound applies to a nonstarred extremizer for all sufficiently large $n$. [Proof](NearStar.md#eventual-equality) |
| Further families at every $n$ | The upper bound holds with at most three avoiders, with a singleton common core and disjoint nonempty petals among the avoiders, or with only two-element avoiders. [Avoider counts](NearStar.md#up-to-three-avoiders) |

### Source audit

- **Simonovits–Sós (1981), Theorem 4, p. 365.** Checked the original journal paper's statement and its proof on pp. 365–370. Applied it only to the subfamily of non-APs of size at most $\lfloor n/20\rfloor$, under the hypothetical empty total intersection. The leading term used is the upper bound $n^2/20$ after discarding the nonpositive binomial term. It is the only specialized external extremal theorem invoked by the new proof. [Original journal paper](https://real.mtak.hu/110468/1/simonovits1981.pdf)
- **Szabó (1999), author version.** Checked Lemmas 2.3, 3.1, 3.2 and 3.4, Corollaries 2.4, 3.3 and 3.5, Theorems 4.1–4.2, and Lemma 4.3 on pp. 6–20. The new proof keeps the priorities of 4.1 while restricting the choices to defective triples. A preferable triple's hull is contained in the member by definition, which is what steps (i) and (ii) use. This avoids the original additional deletion for hull-contained determining triples. The sum of the per-step errors in estimates (i)–(vi) is $O(n(1+\log n)^2)$. The straddling counts and the gcd loss are recalculated explicitly. The classical Basel value supplies the coefficient of the coprime-pair estimate, together with the absolutely convergent Möbius identity derived in the text. [Szabó's author version](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf) · [Euler's original work](https://scholarlycommons.pacific.edu/euler-works/41/)
- **Yang (2026), Lemma 3.3, pp. 5–7.** The thin-case injection is valid. The written staircase argument counts the right-hand supply unconditionally in the **attained** range. If its parameter is an ambient upper bound, first reduce it to the maximum attained right extent. The source's identity for $\Phi(x)$ in (E4) is valid because $\lfloor x/d\rfloor(\lfloor x/d\rfloor+1)/2$ counts pairs of positive multiples ordered with the first at most the second. Verified the remaining totient estimates and the tail calculation after both extents are attained. In particular $6/(22/7)^2-1/2>0.107$, and the displayed single-variable bound is decreasing for $M\ge135$ and negative at $250$. [Yang, v1](https://arxiv.org/pdf/2607.23004v1)
- **Yang's finite check.** The code repository cited in §6 returned “Repository not found” when queried. An independent implementation of the recurrence gave maximum defect one through extent 500. Initialize the column-zero score at height $l$ by $\max(0,l-2)-\max(0,\Phi(l)-2)$. In each next column $r$, take a suffix maximum of the preceding score over heights at least $l$, then add the number of valid cells at height $l$ and subtract the coprime mixed supply and, for $r\ge3$, $\varphi(r)$. Take the maximum after each column $r$, so that each evaluated right extent has its own right supply. The independent proof in [NearStar.md](NearStar.md) avoids dependence on either implementation.

### Disproved or repaired claims

- An ambient right extent does not force right-hand supply in the original staircase argument. For example, take the single interval $[-2,1]$ in the ambient window $[-2,4]$. It covers no positive same-sign pair, while the expression $\Phi(4)-2$ counts four. The attained right extent is one, and the actual positive supply is zero. The attained-extent correction repairs the proof of the same inequality.
- The inequality $|U|-p\ge |G|-1$ used for at most three avoiders cannot be applied unrestrictedly. In $[6]$ with centre $1$, take the eight nonsingleton intervals in $[2,6]$ containing $4$, together with $\{1,3,5\}$. These sets are admissible and the total intersection is empty. There are eight avoiders, four points in $U$, and no positive lines. Thus $4<7$. This family has nine members, below the near-extremal size hypothesis.
- The endpoint remark in Szabó’s Lemma 3.2 needs an exception at the centre. The progressions $[-2,0],[-1,1],[0,2]$ each have a private hull-covered triple, and the first and last share zero as opposite endpoints. Pairwise incomparability still forces distinct left endpoints, which suffices for the stated $O(n\log n)$ bound. The new mixed-family argument avoids this deletion. [Szabó, p. 9](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf)
- The earlier candidate's one-sided and straddling error propagation was conditional on Obligation 5.2. The direct defective-triple count now supplies that step. The proof does not rely on a blanket substitution of the improved error into Szabó's published theorem.

### Threshold elimination

The exact upper bound still needs a uniform argument for families in which no centre has at most three avoiders, the singleton-core property, or avoiders with deficit at most $n/6$. The rooted count exposes how several avoiders may charge the same missing points without supplying distinct omitted pairs. The interval construction compensates by reserving pairs and proving they have enough capacity after accounting for APs and private pairs. Extending that compensation to sparse, straddling, or noninterval avoiders is an open obligation.

A direct attempt to remove the Simonovits–Sós input by using two small anchor sets and the marked-gap bound alone leaves a size-scale conflict. At cutoff $b$, taking a gap bound of order $n/b$ gives $O(n^3/b^2)$ large non-APs. When two anchors meet only at the centre, counting rooted witnesses through the points of two anchors of size at most $b$, with a second anchor as hitting set, gives $O(b^2n+bE_n)$ on the other side of the split. The two displayed leading errors cannot both be made $o(n^2)$ by choosing $b$. A smaller exceptional term does not resolve this conflict.

As finite analytic checks, $n=3,4,5$ follow without a family search. There are no singleton members in a nonstarred family. For $n=3$, this leaves four possible sets. For $n=4$, the pair members are a star or triangle, hence at most three. If the full set is omitted there are at most four triples as well. If it is included each triple is an AP and there are at most two.

For $n=5$, the size-two and size-three members together number at most ten. If there are $k\ge1$ pair members forming a star, there are at most six rooted triples. For $k=1$, at most three more triples avoid the root by meeting the sole leaf. For $k\ge2$, all $k$ leaves must lie in any such triple, giving at most two, one, or zero for $k=2,3,4$ respectively. If the pairs form a triangle, at most seven triples can meet all three edges. If the full five-set belongs, the pair, triple, four-set and full-set counts are at most $4,4,2,1$ since every member is an AP. If the full set is absent, two four-sets can be compatible only when the complementary pair to their intersection is one of $\{4,5\},\{1,5\},\{1,2\},\{2,4\}$. These four edges form a cycle, so at most two four-sets can occur.

When both four-sets occur, at least one triple counted in the upper bound of ten for pairs and triples is forbidden. With no pairs, any four-set contains a non-AP triple. With a pair star, a four-set containing the root has three available rooted triples and at least one is a non-AP. Indeed three nonzero offsets cannot form three pairwise APs with zero. If all have the same sign, their absolute values would have to be pairwise in ratio two. If the signs split, the opposite-sign offset would need the same absolute value as each of two distinct same-sign offsets. With a pair triangle, any four-set containing the whole triangle has all four triples available and some non-AP. If the two four-sets both omit triangle vertices, they omit distinct vertices and their AP intersection is a triple with one triangle vertex $v$. In either four-set, the other two triples through $v$ are available since both contain the second triangle vertex of that four-set. One is non-AP by the same offset argument. Hence the total with two four-sets is at most eleven. The general lower construction attains eleven.

### Conditional statements and open obligations

- The written proof of eventual equality uses the published Simonovits–Sós theorem and the classical Basel sum. There is no unresolved mixed-family assumption in the written proof. The eventual theorem and its specialized literature input are still open Lean obligations.
- No effective global $N_0$ is claimed. Making the stability constants effective, including the centre-selection step, would give a finite threshold but would still leave the smaller general cases.
- The exact upper bound for all $n\ge3$ remains open in this work. The new calculations do not rely on the $n=13,14,15$ computations or identify the nonstarred maximum with the unrestricted maximum.
- Lean formalization is incremental. [Basic.lean](Basic.lean) states the exact-value proposition and checks the lower bound and the exact value for $n=3$. [PrivateTriple.lean](PrivateTriple.lean) proves hull containment and privacy. [Counting.lean](Counting.lean) checks the rectangle inequality, the quadratic deficit, the capacity arithmetic, and the final cardinality cancellation. [TotientTail.lean](TotientTail.lean) checks the all-$m$ totient inequality, including the telescoping sieve and the finite range by kernel reduction. Remaining formal work includes the geometric counting arguments and the asymptotic reduction.

Run the Lean files individually from the `Erdos 272/` project after building `Optional.SetStatement`:

```sh
lake build Optional.SetStatement
for module in Basic PrivateTriple Counting TotientTail; do
  lake env lean "Nonstarred/$module.lean" || exit
done
```

## Compressed counterexample continuation, December 6, 2026

### Proved

- If a compressed family has disjoint transversal pairs, each member chooses exactly one point from each. A fixed-pair count, private witness catalogues and conflict matchings rule out the resulting four-pattern branch at all orders. With the existing three-anchor bound, every compressed counterexample has an empty transversal graph or a star. The result combines a written proof, exact finite arithmetic, and an analytic tail. [Proof](DisjointTransversals.md) · [Arithmetic replay](CertificateManifest.md#disjoint-two-point-transversals)
- At any centre with at least two avoiders, the neighbours are the common intersection of the avoiders and form an AP if nonempty. A missing leaf edge removes its leaf from the entire rooted support. Combining the rooted shadow count with fixed-pair counting excludes at least $n/4$ missing leaf edges at all orders. The analytic tail starts at 32 and a count of 211,573 leaf positions closes the remaining range from 9. In the empty graph, the rooted count also requires at least $n+1$ avoiders at each endpoint. [Star bound](DisjointTransversals.md#a-cutoff-for-stars-with-many-missing-edges)
- If all distinct intersections have at most five points, the pair-shadow bound follows from a signed incidence identity and elimination of the relations supported on short APs. More generally it holds under the diagonal dominance and component conditions in the proof. A counterexample requires a long-intersection component that violates those tests. [Proof](FiveTermIntersections.md)
- The exact nonstarred value holds analytically through $n=7$. For $8\le n\le11$, the short-avoider condition and a single long intersection give exhaustive finite certificates with separately implemented replay. The $n=11$ replay checked 1,113 roots and 3,004,314 proof nodes in about four minutes. [Certificate manifest](CertificateManifest.md#long-intersection-certificates)
- The transversal implications, the graph reduction, and the final numerical estimates for the star bound were checked in Lean. The new declarations depend only on standard Lean axioms. [Lean code](TransversalReduction.lean) · [Verification commands](CertificateManifest.md#lean-transversal-deductions)

### Disproved directions

- Compression, an empty transversal graph and four short avoiders at each point do not themselves contradict admissibility. The seven Fano lines meet all three conditions and are far below the counterexample size. [Example](DisjointTransversals.md#the-remaining-transversal-graph)
- Subtracting the 6-term AP count from the five-term incidence diagonal does make the new expression vanish on a 6-term AP, but gives a negative value on a 7-term AP. The row argument needs a separate treatment of larger intersections. [Calculation](FiveTermIntersections.md#consequences-and-scope)

### Effective threshold and open obligations

The published Lean solution by JenW1N gives an alternative eventual structural reduction. Its sparse-crooked common-point theorem assumes $10^9(\operatorname{Nat.log}_2 N+1)^3\le K$ and $K^4\le N$. Even omitting the logarithmic factor forces $N\ge10^{36}$. The subsequent structural corollary as stated assumes $N^2/2\le|F|$, while a minimum target-size counterexample has $|F|=\binom N2+2<N^2/2$ for $N\ge5$. This audit concerns the cited theorem's applicability and does not use it as an input to any new bound. The inspected downloadable Lean source has SHA-256 `38201774f640e9c673b5e2a7821a1f031adf5bcf59ada9316fcde1f5455ba5bb`. [Result and submission](https://conjectures.io/results/c3277f4a-d573-42a9-bfca-e45fb2cb39ff) · [Lean source](https://conjectures.io/results/c3277f4a-d573-42a9-bfca-e45fb2cb39ff/solution/download)

A practical global cutoff remains open. The remaining counterexample would combine an empty or star transversal graph with a long-intersection component of the kind characterized in the incidence proof and at least four avoiders per centre, including a short one. A further counting or compression argument controlling this component could narrow the search without enumerating all families at successive orders. The stronger global pair-shadow bound and the full Lean formalization remain open.

## Empty transversal graph continuation, December 6, 2026

### Proved

- A long progression through a ground endpoint creates disjoint accounting slack on the one-sided AP lines. This adds $\sum_{j=1}^k(\Phi(\lfloor k/j\rfloor)-\lfloor k/j\rfloor)$ to the required avoider count for a progression of $k+1$ terms. A shared six-term progression raises the quota to $n+6$. The statement also applies when the progression itself is a member and the family has no pair members. [Endpoint proof](EndpointAnchors/Proof.md#an-endpoint-bound-from-a-long-progression)
- In a family without pair members, intersections of length six or seven cannot be the sole obstruction when the long-intersection graph is a matching. The incidence form is block positive semidefinite. In a kernel relation, a long block can only support two opposite coefficients on 6- and 7-APs. Alternating sums over pairs of equal gap eliminate this support, including the possible collision between steps $d$ and $5d/6$. [Incidence proof](EndpointAnchors/Proof.md#long-intersections-forming-a-matching)
- If two distinct anchors cover the ground and share all but $r$ points, any other non-AP member has size at most $2r$. With two distinct members of size $n-1$, privacy and the exact AP count give the desired upper bound for a family without pairs. The arithmetic refinement counts the two anchors separately when they are non-AP. [Almost-full-anchor bound](EndpointAnchors/Proof.md#two-almost-full-anchors)
- In a compressed family, every AP contained in a member is itself a member or is missed by another member. Lean checked the nonempty intersection theorem for finite APs, its compression consequence, and the endpoint and adjacent-centre arithmetic. [Lean module](EndpointAnchors/EndpointBounds.lean)
- Independent replay closes the empty-graph branch with an intersection of size at least seven at $n=12$, at least nine at $n=13$, or at least ten at $n=14$. The $n=12$ replay checked 992 roots and 14,820,935 nodes in 230.78 s. The three completed certificates together retain 15,405,966 proof nodes. [Replay and hashes](EndpointAnchors/Replay.md)

### Limitation and open obligations

The interval-and-triple construction in the proof has an empty transversal graph, an interior intersection of size $n-3$, a short avoider at every point, and at least $n+1$ avoiders at each endpoint. It is compressed and has only $3n-9$ members. Thus those conditions alone permit arbitrarily large orders. The $n=12$ threshold-six pilot emitted 29,134,328 nodes before it was stopped, without a coverage claim. The next smaller domain at $n=12$ has maximum intersection six and a member incident to at least two long edges. A practical global cutoff still requires a new argument using near-extremal cardinality or stronger local structure.

## Corrected summary continuation, December 6, 2026

The progress reference was `Erdos272_nonstarred_proof_summary.pdf`, SHA-256 `0f1745ee7f56e7ce9eeb913d218a5ad6e15cbb642a69ee4c5539ef8a49c8409a`. Proof sketches in the attachment were treated as claims to audit.

### Proved

- When all intersections have at most seven points and there are no pair members, the incidence bound extends from matching long edges to any long-intersection graph that is a union of cliques. A remaining counterexample requires an induced two-edge path. Combining this with the earlier threshold-seven certificate makes a 219-root search sufficient for the empty-graph branch at $n=12$. [Proof](InducedPaths/Proof.md)
- The independent path replay and two star replays exclude all compressed families at the target counterexample size on $[12]$. The lower construction gives $t_{\mathrm{ns}}(12)=67$. [Replay and coverage](InducedPaths/Replay.md)
- A gap of width $d$ supplies a private triple for every point outside its maximal contiguous $d$-run. Members whose selected run covers almost all points can instead be counted by step, using the outside points to pay for intersections between different residue classes. This gives an elementary large-member bound and removes the square-root obstruction in centre selection. [Counting proof](InducedPaths/CentreSelection.md#a-count-for-large-non-ap-members)
- The centre argument together with explicit mixed-family error estimates proves equality for all $n\ge2^{112}$. The proof uses the established near-star result and elementary reciprocal-square bounds. The earlier Simonovits–Sós input and exact evaluation of the Basel sum are unnecessary for this route. This cutoff is much larger than the range accessible to the current finite search. [Effective tail](InducedPaths/CentreSelection.md)
- Lean checked the clique and residue-count arithmetic and the numerical comparisons at the base of the tail. The full proofs and the certificate replay remain outside Lean. [Lean audit](InducedPaths/Replay.md#lean)
- Both star cases are excluded at $n=13$, and the missing-edge star is excluded at $n=14$. A signed-kernel count for $n\in\{12,13,14\}$ shows that any pair-free counterexample covers a 7-AP, giving five reflected core positions at each of the two remaining orders. [Finite replay](InducedPaths/Replay.md#star-roots) · [Covered-core reduction](InducedPaths/Proof.md#a-covered-core-reduction-for-orders-thirteen-and-fourteen)

### Audited claims and remaining work

The private complement catalogue, the prime-valuation bound for irredundant intersections, the conditional pair-graph argument, and the concentration estimate from the new summary check under their stated hypotheses. An explicit family of 18 members on $[15]$ confirms that the unrestricted pair incidence with a constant column can have a row relation even when the transversal graph is empty. The new finite proof does not rely on the summary's 38-root preliminary search. [Audit](InducedPaths/Proof.md#audit-of-other-reductions-in-the-supplied-summary)

The remaining all-order obligation lies within $13\le n<2^{112}$. An exploratory search rooted at an actual $[1,7]$ member in the order-thirteen empty-graph branch reached 2.5 million nodes before completing that root. A practical global cutoff and the exact theorem on the residual range remain open.

## Dec 7 progress PDF and order thirteen continuation

The attachment `Erdos272_Codex_Progress_Dec7.pdf` proposes an elementary tail from $n\ge1{,}220{,}000$, but labels it conditional on auditing the mixed-family and near-star estimates. It does not close $n=13$ or the finite interval below the proposed cutoff. I have not promoted its tail claim to the established section.

The original July 2026 paper by Yang was checked directly. It determines the unrestricted maximum $t(N)$ through $N=12$ and proves that the maximum among starred families is $\binom N2+1+\lfloor(N-1)/4\rfloor$ for every $N$. It does not prove the present nonstarred maximum conjecture at $N=13$ or beyond. Thus its larger unrestricted values do not contradict the target for $t_{\rm ns}$, and its starred bound cannot be used as an upper bound for nonstarred families. [Original arXiv paper](https://arxiv.org/abs/2607.23004)

### Proved or independently checked

- Recomputed the order-thirteen covered-core reduction: there are eight 7-AP positions, five reflection classes. The exact diagonal check for $K'(S)=\binom{|S|-1}{2}-a_3(S)-a_4(S)-a_6(S)$ examined all 7,891 nonempty sets with no 7-AP; it was nonnegative and vanished in exactly the 175 AP cases. This is arithmetic evidence for the stated incidence reduction, not a Lean proof of the reduction.
- Corrected the finite search coverage so reflected supersets are identified only when reflection fixes the chosen core. The resulting root list has 280 cases. In the nonmember branch it fixes a member containing the core and includes the compression obligation that some selected member misses the core.
- Added necessary residual constraints for four distinct avoiders per point, all pair-missing obligations, the short-avoider bound, AP compression inside the fixed member, the prior maximum-intersection-eight reduction, and the endpoint quotas $14$ or $21$ when the core reaches an endpoint. The distinct-avoider coloring bound was added to the independent proof kernel.

### Open

- The first root, with $T=[1,7]$ itself selected, did not finish within 14 minutes. Its partial proof stream was removed and is not a certificate. The implementation and exact coverage description are in [the order-thirteen search folder](../N13N14/CoveredCore/README.md). The finite empty-graph branch remains open, so $t_{\rm ns}(13)=79$ is not established.
- The covered-core diagonal reduction has not been formalized in Lean. The full finite certificate has not been generated or replayed.

The user clarified that the target is lowering the eventual-equality cutoff analytically to $n=13$, rather than finishing a finite search at that order. The core enumeration was stopped. Recomputing the Dec 7 scalar checks at $n_0=1{,}220{,}000$ reproduces the reported values (outward-rounded): the required small-family lower bound is $0.0782594$, its upper bound is $0.0747537$, the mixed-error factor is $M=711.3143$, the avoider bound is $R=9470.924$, and the final near-star ratio is $0.0446344$. These checks verify arithmetic at the endpoint only; they do not audit the combinatorial estimates or prove monotonicity.

The new centre-selection chain cannot simply be evaluated at $n=13$. Its first family-density estimate is $N\ge\delta(n)n^2$, with $\delta(13)=-0.30086$. An exact per-step AP interval count at $n=13$ gives at most 70 AP members of size at least three; at most 12 pair members leaves no positive lower bound on the number of non-AP members from the target size 80. Its chosen parameters also give $t=15>13$ and $m_0\approx0.080<1$. Thus a proof from 13 needs a new argument for AP-dominated families or a stronger exact finite-range structural inequality before the present centre bootstrap can start. The conditional $1{,}220{,}000$ tail is not an established proof and is not being presented as reaching 13.

### Analytic cutoff continuation, December 7, 2026

The user's clarified target is to lower the eventual-equality cutoff to 13. The finite covered-core generator is paused; it has not emitted a certificate. The working folder records that status in [its README](../N13N14/CoveredCore/README.md).

#### Audited locally

- Rechecked the six-class one-sided estimate's second row in [Stability.md](Stability.md). For each step-one avoider start $i_j$, the least avoider endpoint $\ell$ and first non-AP witness endpoint $p_*$ partition the endpoint ranges: the preceding start's pair-only witnesses contribute at most $\ell-R$, step-one avoiders at $i_j$ at most $p_*-\ell$, and non-AP witnesses at most $n-p_*+1$. Their sum is $n-R+1$. Empty non-AP classes use $p_*=n+1$ and contribute zero. The first/last start classes and starts with no step-one avoider are charged to the stated $O(n)$ end allowance. I found no counterexample to this bookkeeping under the stated privacy and intersection hypotheses. This checks the indexing/counting step, not all six class estimates or the later numerical error bounds.
- For $n=13$, the exact maximum counts of AP members of size at least three through one common point, summed over steps $d=1,\ldots,6$, are $46+13+6+3+1+1=70$. In the pair-free branch, a family of size at least 80 therefore has at least 10 non-AP members. This improves the unrestricted subtraction only after the pair-free reduction; allowing up to 12 pair members erases that immediate positive lower bound. The 10-member fact alone does not show those non-AP members share a centre or force a useful avoider bound.
- The exact AP cap is attainable as a collection of APs all through a centre, so subtracting APs alone cannot establish a nonstarred upper bound. The needed improvement must exploit a member avoiding that centre and its intersections with the AP collection, or force substantial non-AP contribution.
- As a lemma-discovery screen, enumerated only the $2^{12}$ possible avoider subsets for each center, not families. If $B$ is one fixed member avoiding $c$, the maximum number of size-at-least-three APs through $c$ whose intersection with $B$ is AP is $46,59,62,64,59,60,56,56,48,42,30,23$ as $|B|=1,\ldots,12$. For $|B|=3$, this caps that one rooted AP subfamily at 62; it does not cap AP members with other centers, nor the additional non-AP members. The exploratory script is [ap_avoider_screen.py](../N13N14/CoveredCore/ap_avoider_screen.py). These numbers are not used as a proof and are not formalized.

#### Open

- No finite analytic inequality has yet improved the Dec 7 cutoff to 13. The current center bootstrap's density bound is negative at 13, its selected threshold exceeds the ground-set size, and the explicit mixed-family errors swamp the quadratic slack at that order. Parameter tuning within that same chain cannot fix the missing positive starting density.
- A concrete next lemma to target is a sharp analytic bound on the number of AP members through $c$ that can coexist with a prescribed avoider $B$ avoiding $c$, refined by $|B|$ and the residue classes of its points. The screen suggests a substantial loss when $|B|$ is small, but an argument must also account for APs with other centers and for multiple non-AP members. Combine that with the exact 13-point AP cap and the pair-free/star split, rather than applying the asymptotic $O(nH_n^2)$ error. No such general lemma is proved yet.
- The proposed $n\ge1{,}220{,}000$ tail in the Dec 7 attachment remains conditional pending a full audit of its inherited mixed-family and near-star estimates. The older $2^{112}$ argument is recorded separately in [CentreSelection.md](InducedPaths/CentreSelection.md); this turn did not re-audit that argument or use either tail to infer the cases below its threshold.

## December 12 manuscript audit

The audit used the supplied 32-page PDF, SHA-256 ece6bb2c8e11c546758b6f995f27d6fea86a2a95a49999b83beb55da5c101cb1. The audited version adds a signed-incidence argument and presents the refined cutoff as a candidate. The written audit supplies the mixed-family floor error, marked-core accounting, and uniform estimates needed to justify the refined cutoff \(n\ge1{,}220{,}000\). The near-star and original tail also survived. This is a written result with exact finite arithmetic, with existing Lean checks for individual supporting lemmas. The universal nonstarred and pair-shadow bounds remain open.

Both restricted pair-shadow regimes in Theorem 12.2 pass the written audit. Example 15.2 independently reproduces a nine-row dependence in the unrestricted augmented incidence matrix. The original TeX and external Python checker were unavailable. The appendix was replayed from the PDF, and the finite capacity and sieve checks were reimplemented separately. See [audit and current scope](Audit/AUDIT.md), [reproduction](Audit/REPRODUCIBILITY.md), and [Lean obligations](Audit/LEAN_OBLIGATIONS.md).

### Lean continuation for near-star and the refined tail

[Geometry.lean](NearStarLean/Geometry.lean) checks the avoider interval geometry, the common interval core under the actual admissibility definition, and the private-point and good-pair avoidance facts. [TailClosure.lean](NearStarLean/TailClosure.lean) checks the final deficit comparison at \(1{,}220{,}000\) and the implication from the near-star cardinal bound and the refined upper deficit estimate to the exact value. These two inputs remain explicit hypotheses of the closure theorem. The interval geometry is now available for proving the near-star counting bound. The rooted resource allocation, few-avoider argument, reserved-pair accounting, and refined concentration estimates are still open in Lean. The [local check instructions](NearStarLean/README.md) list the scope and axiom audit.

### Lean continuation for pair charges, reservations, and the refined deficit

The near-star development now checks the rooted non-AP witness and private charge injection, the finite rooted pair and triple slot count, and the thin-line primitive supply. It also verifies the endpoint-sum count for reserve intervals, that the corresponding rooted triples are forbidden, and that the minimum-gap defective witness is assigned to a missing interval. These facts are split into [the near-star modules](NearStarLean/README.md) and do not assume the desired upper bound. The cardinal conclusion still needs the thick-line primitive supply and positive-window derivation, the few-avoider argument, and the geometric allocation tying the reserve capacity estimates to the rooted count.

The refined calculation now checks equation (34) as an implication from the window-loss, hitting-set, and AP count estimates, and checks its normalized use with the avoider bound. It does not yet establish those estimates at the selected center.

### Lean continuation for thick supply, positive windows, and the two avoider regimes

[ThickSupply.lean](NearStarLean/ThickSupply.lean) now checks the thick-line supply count, the defect-one bound, all three forced window cells, and its use in thick-line reserve capacity. [WindowOmissions.lean](NearStarLean/WindowOmissions.lean) applies the doubling-edge omission count and uniqueness theorem to actual avoiders. [LineReserve.lean](NearStarLean/LineReserve.lean) verifies thin-line reserve capacity, the triangular count for actual reserved slots, and the thick-line capacity with those slots. [GoodCharges.lean](NearStarLean/GoodCharges.lean) checks distinct forbidden positive-line good pairs for a core above the center.

The few-avoider and many-avoider closure theorems take explicit global catalogue allocation and cardinality hypotheses. These are the remaining near-star obligations, including the combined disjoint forbidden-pair supply and the fringe and reserve allocations. The [replay instructions](NearStarLean/README.md) list the new dependencies. Work did not advance the refined deficit past its existing conditional Lean implications during this continuation.

### Full Lean near-star theorem

The full cardinal theorem is now checked as nearStar_bound on Admissible n F, for a center in [n] and all avoiders of size at least n−h with 3n+2≥10h. The global AP catalogue discharges the few-avoider branch with no local catalogue assumptions. The global reserves, private fringe points, and minimum-gap exceptional positions discharge the many-avoider branch. Primitive and reserve overlap is counted by its gcd line, all other charge groups are disjoint, and integer reflection closes the opposite core orientation. The axiom audit reports only propext, Classical.choice, and Quot.sound. [Reproduction and scope](NearStarLean/README.md)

The refined tail closure now invokes the checked near-star theorem. Its remaining substantive hypothesis is the refined deficit estimate. The ordered center selection and mixed count estimates have not been promoted to Lean results.

RefinedTail.lean applies the kernel-checked near-star theorem to the tail closure. Lean also replays the exact rational prime product, rounding coefficient, and finite reciprocal-square sum through 1000 with the stated numerical remainder. These are kernel reductions. The window-loss algebra and its summation also compile. The analytic tail bound, combinatorial sieve application, and choice of a center satisfying the deficit estimate remain to be proved in Lean.

### Lean continuation for the refined deficit

**Proved in Lean.** Anchor incidence at a member gives a point of high rooted degree. The large avoiding AP count uses steps at most 12 and an exact residue-class rectangle sum. Rooted step-one intervals and defective witnesses cannot charge the same endpoint pair. The mixed quadratic product loss and both straddling scalar comparisons compile, as do the finite prime tail and the logarithmic envelopes uniformly above (1{,}220{,}000).

**Conditional in Lean.** From the large-member, short-family, and hitting count estimates with their margin inequalities, the bootstrap finds a center whose avoiders all have size greater than (n/12). At a center with the mixed avoider budget and rooted window and hitting estimates, the normalized deficit is at most .04464 times (n^2) for every avoider. The exact-value closure still needs that controlled center for every putative counterexample.

**Open in Lean.** The weighted marked-core count (22), prime-witness hitting catalogue (24), short-family count (25), and the numerical center margins must supply the bootstrap premises. The actual mixed class cover and its endpoint, gcd and straddling estimates, including (30), must supply the avoider budget. The primitive-pair sieve and actual rooted slot catalogue must supply the window loss. The written cutoff and the kernel-checked near-star theorem retain their existing scope. See the [refined tail theorem map and replay](RefinedTailLean/README.md).

### December 13 Lean continuation

**Proved in Lean.** Equation (33) counts primitive pairs in a signed window with the stated .303 and 2.54 constants and diagonal allowance 1. The proof includes the floor count, finite inclusion-exclusion, prime-tail union estimate, and passage to unordered pairs. Actual rooted APs of length at least three determine extents with total span at most (n(1+log n)) and the stated AP upper count. The same-side window charges cannot be defective, and the hitting catalogue injects all nonexceptional rooted non-APs into pairs that hit the prescribed avoider. The divisor prime-obstruction lemma in §8.3, the weighted-gap accounting, the one-sided AP endpoint rectangle, and the parity exclusions in the step-two straddling branch also compile. [Sieve and replay](RefinedSieveLean/README.md) · [Counting lemmas](RefinedCountingLean/README.md)

**Conditional in Lean.** The rooted window loss follows from the packing bound for actual rooted members against the signed-window slots. The refined deficit theorem also needs the selected center's mixed avoider budget and the prime-witness hitting estimate.

**Open in Lean.** The packing argument still has to fit all witnesses and AP endpoints into the slot budget. The marked-gap weighting and size-band count (22), private prime-witness catalogue and exception budget (24), short-family estimate (25), and center margins are needed for center selection. The six-class allocation, its gcd errors, and the non-AP avoider count (30) still block the mixed-family budget. The full cutoff remains conditional in Lean.

### Rooted slot packing and the center and mixed counts

**Proved in Lean.** The rooted slot packing and the resulting rooted-window loss hold for actual admissible families. Every rooted non-AP, including a non-AP triple, has its own private pair. The affine map on primitive window pairs is injective, with the ground offset gcd recovering the step. Private pairs in the window are mixed and occupy disjoint cells from the rooted APs. The union bound for the two pair catalogues and the per-step rectangle count give the claimed packing inequality. All audited dependencies are standard Lean axioms.

**Proved in Lean for center selection and mixed counting.** The nondefective extensions of a consecutive gap determine a progression of the gap step. Every outside point supplies a private marked triple. The AP and private-pair endpoint-deletion terms are bounded by (3n(1+log n)) and (2n), respectively.

**Conditional in Lean.** The refined deficit bound now follows from a mixed avoider budget at the chosen center and a bounded exception set for each avoider. **Open in Lean.** These require the remaining weighted core and short-family estimates, center bootstrap margins, exceptional-witness construction and count, and the remaining mixed-family estimates. The full exact-value theorem at $n\ge1{,}220{,}000$ remains conditional. [Packing replay](RootedPackingLean/README.md) · [Counting lemmas](CenterCountsLean/README.md)

### December 14 addendum audit

The new local shadow bounds, codegree and private-triple lemmas, short-intersection stability and transfer passed the written audit. The matching, anchor and finite-test deductions use the near-star premise. The standalone wording of the hitting lemma should name ambient admissibility explicitly; the audit includes a symbolic witness to the unrestricted reading. The original rank obstruction was independently reproduced. The refined \(1{,}220{,}000\) cutoff remains conditional in this audit, and no new universal cutoff is asserted. The exact matching TeX sources were unavailable, so the audit preserves the original and addendum PDFs and provides separate checked edits. [Report and proof inventory](AddendumAudit/AUDIT_REPORT.md) · [Dependency ledger](AddendumAudit/LEMMA_LEDGER.tsv)

### Refined straddling and mixed-family bounds

**Written audit.** The straddling counts and the six one-sided classes yield (32) from the stated earlier large-member and private-witness inputs. The Class 6 error uses a common Möbius cutoff across its three gcd rectangles. An alternate step-two proof excludes all rooted APs of even step and uses the actual unit window, an odd reciprocal-square bound, and a linear-harmonic error.

**Proved in Lean.** Actual residue counts and private charges give both straddling contradictions, given the bounded exceptions and $105n$ non-AP budget. The step-two proof uses the alternate odd-step argument. The finite weight, Class 6 scalar rounding and harmonic summation bounds, the numerical deduction of (30) from core counts, and the one-sided implication from the six-class allocation to (32) are checked.

**Open in Lean.** The bound (30) still needs the actual weighted large-member counts. The one-sided allocation and its gcd catalogue, the center-selection margins, and the bounded exceptional catalogue still need to be derived from admissibility. [Mixed-family audit and replay](MixedAvoiderLean/README.md)

### One-sided allocations and the weighted large-member count

**Proved in Lean.** Priority-minimal private pairs and the $2n$ endpoint deletions are constructed from actual rooted members once the hitting exceptions are given. The Class 1 exclusion, the local Class 2 exclusions and list budget, the fixed-step Class 3 count, the Class 4 and 5 slot counts, and the Class 6 residue and gcd allocations compile. The gcd density uses Mathlib's inverse Dirichlet-series identity with the finite cutoff controlled separately.

**Disproved as stated and repaired.** Reading “consecutive-gap run” literally, the example $\{1,3,5,6,7,9,11,13\}$ has no equal-gap run longer than four points while $(1,3)$ has just one defective extension. The corrected proof uses longest AP subsets. Lean proves the example's witness calculation, the private-witness lemma for longest cores, the at-most-one-spoiled-gap count per outside point, and the weighted deep-member bound (18). The complementary branch now verifies the outside multiplicities, the within-residue bound, the $2n$ core depth, and the selected-core pair counts. Lean combines the two branches into the full (30) estimate and passes it to the straddling theorem.

**Open in Lean.** The actual Class 2 start catalogue, the global one-sided allocation and final sum, and the outstanding center and exceptional-witness estimates still block the refined cutoff. [Proof details and replay](OneSidedAllocationLean/README.md)


## December 15 continuation

**Kernel checked.** The actual priority catalogue and retained APs supply every term in the global one-sided allocation. The proof checks the Class 2 endpoint deletion and unused starts, both Class 6 per-step cases, and the summation. The signed exception catalogue counts both the members that miss the hitting condition against a fixed avoider and the larger filter of all exceptional-triple owners, which is required in (25). The prime reciprocal bound uses an exact rational prefix through 90 and a decreasing reciprocal estimate on the eight residue classes. The center hitting bound (24), actual non-AP density (26), shallow size-band estimate (21), and deep-member contribution to (22) also compile.

**Conditional in Lean.** At $n\ge1{,}220{,}000$, an actual admissible counterexample with a center whose avoiders all exceed $n/12$ is ruled out by the checked mixed-family, rooted packing, deficit and near-star chain. The public exact-value declaration expresses this sole remaining premise.

**Open in Lean.** Center selection still needs (22), (25), and the uniform parameter comparisons of the bootstrap. The remaining step for (22) is to combine the disjoint geometric bands and certify the total coefficient. Equation (25) separately needs the small-family decomposition and the count of disjoint cores in each residue with an outside witness. [Declarations and replay](OneSidedAssemblyLean/README.md)


## Geometric bands and short-family counts

**Kernel checked.** The disjoint size bands in (22) give the first-band coefficient $15.05$ and later-band coefficient $8.51$. The positive-index geometric weights sum to at most $1/4$. Together with the deep contribution this proves (22). The short-family work checks the $2n+hn/(Ld)$ same-residue count, sums the step bounds, and checks the $mvn/(h+1)$ charge when the required anchored private witnesses are supplied. [Center audit](OneSidedAssemblyLean/CENTER_AUDIT.md)

**Kernel checked.** For surviving short members, the gcd-closed divisor family selects one residue class, whose member points form the anchored AP core. Every outside point gives a private triple through the two anchors. The longest-core proof sends a competing AP's points on the core lattice to their successors in that AP, with at most one exception at the last point. Reflection supplies the other orientation. The two short-family charges and the stronger exceptional-owner filter now combine into (25). [Center audit](OneSidedAssemblyLean/CENTER_AUDIT.md)

**Kernel checked.** The uniform inequalities close center selection with $x=(n/1{,}220{,}000)^{1/21}$, avoider cutoff $\lceil609x^7\rceil$, and member-size cutoff $\lceil1948x^9\rceil$. The short-family budget is at most $0.075n^2$ and the density and (22) require more than $0.0782n^2$ in the short-avoider branch. The exact_refined_tail declaration proves both attainment and the upper bound for all $n\ge1{,}220{,}000$. Its only printed axioms are propext, Classical.choice, and Quot.sound. The universal cardinal and pair-shadow claims remain open. [Final declaration](OneSidedAssemblyLean/CenterAnchor.lean)


## Proposed cutoff 820 audit

The original arithmetic reproduces 36 groups, 25,674 threshold pairs and 71,843 ordinary-count intervals. The first-contact inference with size cap (r-1) fails for admissible families. Lean verifies the size cap (r) for every contact other than the last short-core point. With the larger cap, the first fixed-width group fails to advance at (r=s=17), (P=147426). Subdividing failed board groups gives 56 terminal groups and covers every (820\le n<1000) with 38,852 threshold pairs and 112,941 intervals. A separate exact-arithmetic implementation reproduces the interval bounds.

Lean checks that a two-point transversal can be adjoined, that a unique disjoint member can be replaced in a putative counterexample, and that the large-member subfamily is nonstarred once the two-point exclusion holds. It also checks board embedding, both joint-charge inequalities from their counting premises, the long-label interval injection and the (n\ge1180) scalar comparison. The arbitrary-board fixed-pair bound and upstream imported estimates still need proofs before the 820 endpoint gate can pass. [Audit and dependencies](Cutoff820Audit/AUDIT_820.md)


## Arbitrary-board contact packing and exclusion budgets

**Kernel checked.** For retained sites $U$, root $c$, and witness $B$ omitting $c$, the hitting catalogue has exactly $\binom{|U\setminus\{c\}|}{2}-\binom{|U\setminus(\{c\}\cup B)|}{2}$ slots. Each crooked row outside the exceptional-owner class has an anchored AP core. Every point of the row outside that core contributes an unordered private pair with the contact anchor. Different rows cannot share a charged pair. The AP-deletion distance uses the largest AP subset by cardinality. For cap $j$, the contribution from exceptional owners is at most $j$ times the size of their local pair catalogue. Removing all earlier contact points and applying the injection on each remaining board proves the ordered capped-deletion bound. The singleton-contact case gives $|U|-2$ plus the size of the local exception catalogue for the fixed-pair count. When the fixed pair has prime gap and brackets every counted row, an interior site generates the entire endpoint interval with the pair. This gives the exact $|U|-2$ bound on arbitrary retained boards in that case. [Contact packing](Cutoff820/ContactPacking.lean) · [Prime-gap case](Cutoff820/FixedGap.lean)

**Disproved shortcut.** The non-AP $\{1,3,4,5,7\}$ has no defective triple containing the fixed pair $\{1,7\}$. The triple $\{1,3,4\}$ is defective because its hull contains the missing site $2$. This refutes the claim that every crooked fixed-pair row supplies a private third site by this rule. It leaves the sharp counting statement open. [Lean counterexample](Cutoff820/ContactPacking.lean)

**Kernel checked.** If two distinct avoiders of $c$ have a noninterval intersection, its size is at most $\lceil n/2\rceil$. On the nonroot board, assign every site outside their intersection to one avoider whose complement contains it. The two disjoint parts of sizes $a,b$ force $\binom a2+\binom b2$ missing rooted three-point members, at least $q(q-2)/4$ for $q=n-1-\lceil n/2\rceil$. The two-point budget separates crooked rows containing both endpoints from the two exclusive classes. It uses the fixed-pair estimate for the common class and deletes the absent endpoint from the board of each exclusive class. [Lean declarations](Cutoff820/ExclusionBudgets.lean)

**Open.** Eliminate the local exception allowance for the sharp arbitrary-board fixed-pair bound and replace the coarse weighted exception allowance by the estimate used in the cutoff calculation. The concentration argument also needs its outside-enclosure losses and the corresponding stock comparisons. The two-point budget needs a uniform estimate strong enough to supply the numerical premise of the exclusion. The primary preprint and supplement remained inaccessible, so the correspondence with their exact hypotheses is unverified. [Audit ledger](Cutoff820Audit/AUDIT_820.md)


## Divisor chains, disjoint contact charges, and enclosure losses

**Kernel checked.** If the positive divisors of the fixed gap form a chain under divisibility, the crooked count on an arbitrary retained board is at most $|U|-2$. This includes every prime-power gap and imposes no restriction on sites outside the anchor interval. A row having a defective triple through the original pair uses its private third site, which is absent from every other counted row. For the remaining rows, use the smallest step of a full run between the anchors. Every present site generates a run on its gcd step, so comparability makes the smallest step divide all row offsets. The first two sites on that step have a defective extension because the row is crooked. The extension site cannot be the original upper anchor, which belongs to the full run. If its site were reused by another row in this class, the row with the finer step would also contain the coarser step's first two sites, contradicting privacy of that defective extension. [Lean declaration](Cutoff820/FixedGap.lean)

**Kernel checked.** If every root-to-contact gap has divisors forming a chain, the unweighted crooked count is bounded by the exact hitting-slot count on the retained board. Process contact sites one at a time. The rows containing a contact use the fixed-pair count, and the remaining rows omit that site. The corresponding pair catalogues are disjoint because only the first contains the processed site. [Lean declaration](Cutoff820/DivisorContact.lean)

**Kernel checked.** On each retained first-contact board let $H$ be its hitting-pair catalogue and $E$ its local exceptional catalogue. The capped deletion weight is bounded by $|H|+(j-1)|E\cap H|+j|E\setminus H|$. An occupied exceptional slot inside $H$ contributes one unit to the hitting count, so the additional charge is at most $j-1$. Slot ownership is unique across rows. At cap one only exceptional slots outside $H$ add to the bound. The same argument sharpens the unrestricted fixed-pair bound by excluding all slots that hit the second anchor. [Lean declarations](Cutoff820/ContactPacking.lean)

**Kernel checked.** The two-point crooked-row estimate uses the exact shared fixed-pair count for prime-power gaps and the sharper contact estimates on the two exclusive boards. For the concentration geometry, take $q=n-1-\lceil n/2\rceil$ sites from the union of two complements when the avoiders have a noninterval intersection. Partition these sites between their respective complements. If $w$ of the sites are in two disjoint enclosure wings and $m$ is the number of missing rooted triples outside the cross-wing pairs, then $(4q-w)^2\le64m+32q+2w^2$. The proof bounds cross-wing pairs separately in each complement part by the product of its two wing counts. [Lean declarations](Cutoff820/ExclusionBudgets.lean)

**Open.** If the gap has incomparable divisors, the smallest available run need not divide all the generated steps. Even if two rows each have a smallest step under divisibility, their steps may be incomparable, so witness privacy does not settle a collision. The weighted contact estimate still needs the displacement-by-displacement reserve in the archive, including an unrestricted unweighted bound. The enclosure loss needs to be combined with the genuine-stock and concentration constraints. The two-point proof still needs its remaining genuine-stock and exclusive-minimum estimates and uniform comparisons. The original O'Keefe PDF and supplement were inaccessible on this pass. [Audit ledger](Cutoff820Audit/AUDIT_820.md)


## Interior gcd reserves and genuine AP stock

**Kernel checked.** Rows with a defective triple through the fixed pair have private third sites. Remove these sites from the board of the remaining rows. For a row whose full anchored runs fail gcd closure, the prime-obstruction theorem gives a private triple at offsets $gp,gq$ with $p<q$. For $d=gp$ and $b=(v-u)/d$, fixing $(d,q,p)$ determines the triple, so the number of such rows in class $d$ is at most $\sum_{q\mid b,\ q\ \mathrm{prime}}(q-2)$. Euler's product bounds this by $\varphi(b)$. The row contains the full run of step $d$. Its interior sites with offset having gcd exactly $d$ with the gap give a reserve of size $\varphi(b)$. Distinct $d$ have disjoint reserves. This yields the exact $|U|-2$ bound whenever every row without a defective triple through the fixed pair fails gcd closure. If all rows lie between the anchors, every remaining crooked row satisfies that condition, so the bound holds without a restriction on the fixed gap. [Incomparable steps](Cutoff820/IncomparableSteps.lean)

**Kernel checked exterior obstruction.** For fixed step $d$ and exterior gcd on the right, two distinct rows cannot choose witnesses at different positions on that part of the board. The larger witness forces the earlier site through its hull with the original anchors. Between incomparable steps the same exterior site really can be shared. For anchors $1,7$, the rows $\{1,3,5,7,13\}$ and $\{1,4,7,13\}$ have AP intersection $\{1,7,13\}$ and contain every hull through the original pair. The site $13$ supplies a defective extension through the first step of each row. This refutes injectivity of the exterior-site assignment alone. [Lean declarations](Cutoff820/IncomparableSteps.lean)

**Kernel checked genuine AP stock.** For each step the AP members of length at least three have a common site, found as the largest start among rows of that step. Encoding both endpoint distances in step units places the members in a rectangle with the length-one and length-two positions removed. Balancing proves the stock $\sum_{d=1}^{\lfloor(n-1)/2\rfloor}(\lfloor((\lfloor(n-1)/d\rfloor+2)^2)/4\rfloor-3)$. The Basel sum, the harmonic bound and the numerical upper bound on $\pi$ give the analytic envelope $(329/800)n^2+n\log(n/2)+1$. Lean checks all three archived small-avoider stock comparisons for $n\ge820$. It also proves the two-point upper bound for $n\ge820$ when the combined exclusive budget is at most $\lfloor n^2/15\rfloor$ and either the transversal gap is a prime power or all crooked rows through the transversal are bracketed by it. [Genuine AP stock](Cutoff820/GenuineStock.lean) · [Stock comparisons](Cutoff820/StockComparisons.lean)

**Open.** The exterior collision requires a reassignment of sites across some incomparable steps. Resolving collisions in the exterior classes and proving the sharper weighted contact estimate are still required for the unrestricted argument. The stock comparisons here also leave the large-avoider concentration and the uniform bounds for unrestricted exclusive minima open. The preprint PDF and supplement were still inaccessible, so the source hypotheses of those remaining branches have not been independently verified. [Audit ledger](Cutoff820Audit/AUDIT_820.md)
