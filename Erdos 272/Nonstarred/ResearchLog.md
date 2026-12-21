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


## Uniform scalar comparison for large exclusive minima

**Proved as a scalar inequality.** The numerical comparison in the archive's (14.8) test holds uniformly for $n\ge820$. This uses its upper-bound formula as input and leaves open the argument that an arbitrary family with a two-point transversal satisfies that formula.

The length-nine stock itself bounds genuine APs. Progressions of a fixed step lie on one residue line and share a site by the interval intersection property. Write the two endpoint extensions from that site as $(i,j)$ with $0\le i\le a$, $0\le j\le b$. For $a+1\le b$, balancing from capacities $(a,b)$ to $(a+1,b-1)$ preserves the count of each allowed sum $i+j$ under an injection. Keep the pairs with $j<b$ and send each displaced pair $(i,b)$ to $(a+1,b-a-1+i)$. The new coordinate is nonnegative and at most $b-1$, the first coordinate is unused by retained pairs, and the sum is unchanged. Iterate until the capacities differ by at most one. Including extra sites on the residue line can only enlarge the catalogue. This proves the balanced endpoint count used for every step and minimum length.

Write $N=n-1$ and let $S(L,k)$ be the balanced single-step stock in the archive. Set $G_k(n)=\sum_{d\le N/(k-1)} S(1+\lfloor N/d\rfloor,k)$. For a line of length $m+1$, the difference $S(m+1,3)-S(m+1,9)$ is the sum of the first increments from the following list, stopping when the index exceeds $m$. The indices run from $2$ to $14$.
$$
(c_2,\ldots,c_{14})=(1,2,3,3,4,4,4,3,3,2,2,1,1).
$$
For $m\ge14$ both endpoint capacities are at least eight, so the difference is $36-3=33$. The shorter lines give the other entries directly from the balanced rectangle. In particular, the triangular inclusion–exclusion must retain its signed intermediate value for line lengths nine and ten.

Summing over steps gives
$$
G_3(n)-G_9(n)=\sum_{j=2}^{14}c_j\lfloor N/j\rfloor
\ge \frac{323419}{60060}N-33\ge 5n.
$$
The last difference is increasing and exceeds $277$ at $n=820$. Also $S(n,9)=\lfloor(n+1)^2/4\rfloor-36\ge (n+1)^2/4-37$. Consequently the quotient in the archive's upper bound,
$$
\left\lfloor\frac{2\binom{n-2}{2}+5N+7n-2S(n,9)}6\right\rfloor,
$$
is at most $n^2/12+n+13$. With the proved genuine AP envelope, the full scalar expression $N+84+G_9(n)$ plus that quotient is at most
$$
\left(\frac{329}{800}+\frac1{12}\right)n^2+n\bigl(\log(n/2)-3\bigr)+97.
$$
Use $\log 410<61/10$ and $\log(n/820)\le n/820-1$ to replace the logarithm by $51/10+n/820$. The difference between $\binom n2+1$ and the resulting bound is at least
$$
\left(\frac12-\frac{329}{800}-\frac1{12}-\frac1{820}\right)n^2-\frac{13}5 n-96>0
$$
for $n\ge820$, by replacing one factor of $n$ in the quadratic term by $820$. The bound $\log 410<61/10$ follows from the positive terms of the exponential series, through degree 26. Independent integer evaluation of the original scalar expression for $820\le n<2500$ has minimum slack $3364$, at $n=841$.

**Open.** To use this comparison in the cutoff, derive the (14.8) upper bound from admissibility for large exclusive minima. The unrestricted fixed-pair and weighted contact estimates, large-avoider concentration, and the structural inputs to the short-core interval certificate still remain open.


## Exterior collision repair for gaps that are products of two distinct primes

**Written proof.** For an arbitrary retained board $U$, the fixed-pair crooked count is at most $|U|-2$ if the gap $m=v-u$ is $pq$ with primes $p<q$. Rows may extend outside the anchors.

First assign a private third site to every row with a defective triple through $\{u,v\}$. These sites are absent from every other row containing the pair. Each remaining row contains the hull of every triple through the pair. Its full runs in $[u,v]$ have steps among $1,p,q,pq$, and every site $z$ of the row generates the run of step $\gcd(m,|z-u|)$.

A row whose full-run steps fail gcd closure contains the runs of steps $p$ and $q$ but omits the run of step one. It therefore contains $u+p,u+q$ and omits $u+1$. Two distinct rows of this type would share the defective triple $\{u,u+p,u+q\}$, so at most one occurs. Assign it $u+q$.

Each remaining row has a smallest run step $d$ that divides every full-run step. Thus all its sites are on the lattice of step $d$, and $u,u+d$ are consecutive in the row. The gap-core argument supplies a site $z$ whose triple with $u,u+d$ is defective. It is outside $[u,v]$ because the row contains the full central run. Moreover $\gcd(m,|z-u|)>d$. If the gcd were $d$, the hull through $u,v,z$ would already fill the step-$d$ lattice between the extrema of the defective triple. This works on the left because $\gcd(u-z,v-z)=\gcd(u-z,m)$. In particular $d\ne m$.

Assign each such row its chosen exterior witness, with one change. If $d=p$ and the witness gcd is $m$, assign $u+p$ for a left witness or $u+2p$ for a right witness. Both sites are in that row since $q\ge3$. On either side there is at most one such row. If two used witnesses on the same side, the hull of the farther witness through $u,v$ contains the nearer witness because both are on the step-$m$ lattice. The farther row also contains $u+p$, violating privacy of the nearer row's defective triple. This includes equal witnesses.

The two reassigned sites are distinct from each other and from $u+q$. Two rows still assigned to the same exterior site cannot have comparable steps, since the row of finer step contains the coarser row's anchor $u+d$ and would share its defective triple. The only incomparable steps are $p$ and $q$. A witness shared by such rows has offset divisible by both primes, so its gcd with the gap is $m$ and the row of step $p$ was reassigned. All assignments therefore use distinct sites of $U\setminus\{u,v\}$.

**Open in Lean and for general gaps.** This repairs the explicit exterior collision at gap six and all its two-distinct-prime analogues. A gap with more divisors can have several incomparable steps and several possible exterior gcds for each step. The same reassignment requires a larger capacity argument.


## Exterior capacity for gaps coprime to six

**Written proof.** The exact fixed-pair bound $|U|-2$ holds on arbitrary retained boards whenever the gap $m=v-u$ is coprime to six. Remove the private third sites used by rows having a defective triple through the original pair. No remaining row contains those sites. Each remaining row receives a step class $d\mid m$ in one of the following two ways.

- For a row whose full-run steps fail gcd closure, take the prime-obstruction witness at offsets $gp,gq$ with $p<q$, and assign $d=gp$. For $b=m/d$ the parameters satisfy $q\mid b$, and fixing $d,q,p$ fixes the private triple. Thus there are at most $\sum_{q\mid b,\ q\ {\rm prime}}\pi(q-1)$ such rows in class $d$, where $\pi(x)$ counts primes at most $x$.
- For a row whose full-run steps are gcd closed, take their minimum $d$. Its exterior defective extension has a site of gcd $e=\gcd(m,|z-u|)>d$, and $d\mid e$. For fixed $d,e$ and a fixed side of the anchor interval there is at most one such row. The hull of the farther site with the original pair contains the nearer site, which is on the step-$e$ lattice. The farther row also contains $u+d$, violating privacy of the nearer defective triple. This works on the left as well as the right. There are $\tau(b)-1$ choices for $e/d>1$, so the exterior rows cost at most $2(\tau(b)-1)$ in class $d$.

Every class that occurs has $b>1$. Its step-$d$ run supplies all $\varphi(b)$ interior sites whose offset has gcd exactly $d$ with $m$. These sites lie in the retained board and survive the deletion of the private sites, since they lie in each row charged to the class. Distinct classes have disjoint reserves. It therefore suffices that
$$
2(\tau(b)-1)+\sum_{q\mid b,\ q\ {\rm prime}}\pi(q-1)\le\varphi(b).
$$
For a prime power $q^a$ with $q\ge5$, the left side is $2a+\pi(q-1)$. At $a=1$ it is at most $q-1$, since $\pi(q-1)\le(q-1)/2$ by counting two and the odd candidates. Increasing $a$ multiplies the totient by $q$, increasing it by at least two, which proves the prime-power case. To multiply two coprime factors already satisfying the inequality, write their divisor counts as $A,B\ge2$ and their prime-count sums as $2+E,2+F$ with $E,F\ge0$. The product of their totient lower bounds exceeds the required bound for their product by
$$
(2A+E)(2B+F)-(2AB+2+E+F)
=2AB-2+(2A-1)F+(2B-1)E+EF\ge0.
$$
Multiplicativity completes the capacity inequality for every divisor of $m$ when $m$ is coprime to six. The gap one is covered by the consecutive-pair argument.

**Open in Lean and mixed factor cases.** This reserve proof absorbs all exterior collisions for gaps with no factor two or three. Its arithmetic capacity may fail for quotient classes divisible by two or three, for which some exterior rows must retain their own sites or be reassigned to another class.


## Odd anchor gaps

**Written proof.** The preceding capacity argument extends to every odd gap. The only odd quotient classes $b>1$ it needs to exempt from their exterior reserve are $b=3$ and $b=15$.

For $b=3^a$ with $a\ge2$, the capacity inequality is $2a+1\le2\cdot 3^{a-1}$. This holds at $a=2$ and is preserved on increasing $a$. If the exponent of three is at least two, the coprime product argument from the preceding entry now applies with the other prime powers. If $b=3C$ with $C$ coprime to six and $C>1$, put $T=\tau(C)$ and $E=\sum_{q\mid C,\ q\ {\rm prime}}\pi(q-1)$. The required bound for $b$ is $4T-1+E$. The previous capacity inequality gives $\varphi(3C)=2\varphi(C)\ge4T-4+2E$, which suffices if $E\ge3$. The remaining possibility has $C=5^a$. Its inequality is $4a+5\le8\cdot5^{a-1}$, valid for $a\ge2$ by induction. This proves the claim on exceptions.

In each of the two exempt classes, charge the rows exhibiting the prime obstruction to the same interior totient reserve as before. Charge the exterior rows in those classes directly to their chosen exterior sites. The two possible steps $m/3,m/15$ are comparable by divisibility whenever both occur. Thus the original privacy argument prevents repeated exterior sites within this group. All other classes charge only to their interior reserves. The earlier private-third-site rows use sites absent from these remaining rows, so all the assignments are compatible. This yields the exact $|U|-2$ bound for every odd gap, with no assumption on how far the rows extend.

**Open in Lean.** The argument is independent of the published cutoff source. The mixed classes at even gaps still need a simultaneous reassignment.


## Lean replay of exterior reserves and the large-exclusive split

**Kernel checked.** A gcd-closed family member with no defective triple through the original pair has an exterior defective witness on its minimum-step lattice. Lean proves that the gcd of the exterior offset with the anchor gap is strictly larger than the row's step. It checks both sides of the interval and shows that the same side and gcd allow at most one row per step. Comparable steps cannot share a selected exterior witness. A prime obstruction also forbids another row with a full run of step dividing the obstruction's missing gcd. [Exterior witness proofs](Cutoff820/ExteriorWitnesses.lean)

**Kernel checked.** For gaps that are products of two distinct primes, the left and right collisions of the smaller step move to two different interior sites. The possible row whose full runs are not gcd closed uses a third interior site. For odd gaps, Lean packs the prime-obstruction and exterior slots into the same disjoint totient reserves. Quotient classes $3$ and $15$ send their exterior rows to the original witnesses, with comparability proving that those assignments are disjoint. The same capacity theorem covers even gaps of the form $2p^k$ with $p\ge5$ prime. In that case $2$ and $2p$ are the only classes that need the exterior assignments. [Distinct-prime proof](Cutoff820/DistinctPrimeGap.lean) · [Reserve theorem](Cutoff820/ExteriorReserves.lean) · [Capacity arithmetic](Cutoff820/OddGapCapacity.lean)

**Even-gap obstruction to a counting shortcut.** With the reserve of each class used only within that class, quotient $4$ requires two exterior assignments after its two central sites, and quotient $6$ can require five after its two central sites. Under the rule that classes using the same side and normalized gcd $f$ must form a divisibility chain, their available gcd labels per side are $f=1,2,3$. At each label at most one of the two classes can be free. This supplies six exterior slots for a demand of seven. This is an obstruction to that allocation rule, not a counterexample family. The compatibility between obstruction rows and finer exterior runs supplies an additional constraint that this test does not use.

**Kernel checked toward (14.8).** When both exclusive minima are at least nine, any genuine AP of length below nine contains both anchors. Encode it by the two anchor indices and the length, three distinct sites of $\{0,\ldots,8\}$. Equality of the three-site codes recovers the sorted indices, length, step and start. This gives the constant $\binom93=84$. The exact fixed-pair count bounds the common crooked rows in the checked gap classes. The resulting family split bounds the total by $n-2+84$ plus the long genuine AP count and the exclusive crooked count. [Short AP count](Cutoff820/ShortTransversalStock.lean) · [Family split](Cutoff820/LargeExclusiveSplit.lean)

**Kernel checked for $2\cdot3^k$.** The two sides may use different chains of quotient classes for free exterior assignments. A collision uses the same exterior site and hence occurs on the same side, so the comparability proof applies separately to each chain. Use the chain $\{2,6,18\}$ on the left and $\{3,6,18\}$ on the right. Classes $2$ and $3$ each need one free side. The remaining demand after freeing one side is respectively $1$ and $2$, equal to their totient capacities. Classes $6$ and $18$ use both sides and reserve only the single prime-obstruction slot. Odd classes $3^j$ for $j\ge2$ already fit their own reserves. For even classes $2\cdot3^j$ with $j\ge3$, the capacity inequality is $4j+3\le2\cdot3^{j-1}$, valid at $j=3$ and preserved on increasing $j$. The theorem applies to any retained board in its original coordinates. [Side-specific reserves](Cutoff820/ExteriorReserves.lean) · [Capacity arithmetic](Cutoff820/OddGapCapacity.lean)

**Kernel checked for $2^a p^b$ with $p\ge13$ prime.** Free both sides for quotient classes $2,4,8$. The other pure powers of two fit their totient capacity, as do the pure odd prime powers. For a mixed quotient $2^i p^j$, $i,j\ge1$, the demand is at most $2((i+1)(j+1)-1)+(p-1)/2$ and the capacity is $2^{i-1}p^{j-1}(p-1)$. The comparison starts at $(i,j)=(1,1)$ and is preserved when either exponent increases. Lean also proves that no choice of one free chain per side can meet all the class capacities if $12$ divides the gap. Quotient $6$ needs to be free on both sides, while $4$ needs at least one free side, and the classes are incomparable. [Capacity arithmetic](Cutoff820/OddGapCapacity.lean) · [Obstruction](Cutoff820/LargeExclusiveSplit.lean)

**Kernel checked for $2^a p^b$ with $p\ge5$ prime.** Retain only prime-obstruction slots $(q,r)$ with $r$ dividing the row-step class $d=m/c$, where $c$ is the quotient class. This keeps every charged row since the interior witness has $d=gr$ and $r<q$. For a gap $m=2^a p^b$, the only possible ordered primes in a slot are $q=p$, $r=2$, so the mixed classes have at most one interior slot. Choose the free chains $\{2,4,8\}$ and $\{2,2p,4p\}$. Quotients $2,4,8$ have respective remaining exterior demands at most $0,2,3$, fitting their capacities $1,2,4$. Quotients $2p,4p$ each save one exterior side and have demand at most $4,6$, fitting $p-1,2(p-1)$. For mixed classes $2^i p^j$ outside these two exceptions the full budget starts at $(i,j)=(3,1)$ or $(1,2)$, with respective demands $15,11$ and capacities $4(p-1),p(p-1)$. Increasing either exponent multiplies the capacity by at least two and at most doubles the demand. Pure odd prime powers already fit. The generalized Lean packing theorem verifies that every private witness belongs to the supplied slot catalogue. The refined theorem is used in the two-point family split. [Catalogue theorem](Cutoff820/ExteriorReserves.lean) · [Capacity proof](Cutoff820/OddGapCapacity.lean)

**Kernel checked in a restricted (14.8) case.** For anchors $u,v$, let $B$ omit $u$ and contain $v$, and let $C$ omit $v$ and contain $u$. Every row exclusive to $u$ meets $B\setminus\{v\}$ and is counted on the board with $v$ deleted. When all these contact gaps and their counterparts at $v$ are in the verified range, summing fixed-pair counts gives an exclusive crooked count at most $w(n-3)$, with $w=(|B|-1)+(|C|-1)$. For $12w\le n$ and $n\ge820$, Lean checks that this is at most the archived quotient with denominator six. The calculation uses $S(n,9)=\lfloor(n+1)/2\rfloor(\lfloor n/2\rfloor+1)-36$. [Contact count and comparison](Cutoff820/LargeExclusiveSplit.lean)

**Disproved as a rowwise charging rule.** The nine-site row $\{1,3,4,5,6,7,8,9,10\}$ has only two defective triples through $7$, namely $\{1,6,7\}$ and $\{1,7,8\}$. It occurs as an exclusive crooked row in an admissible family with transversal $\{7,11\}$ and both exclusive minima nine. Thus charging each exclusive crooked row to six distinct defective triples through its anchor cannot suffice. [Example and verification](Cutoff820/LargeExclusiveSplit.lean)

**Open.** Gap classes outside the verified ranges still need a sharper use of compatibility. The general exclusive crooked term in (14.8) needs a family-level argument for large omitters and unrestricted contact gaps. The audit could read the archived arithmetic, while the primary PDF remained inaccessible.


## Normalized gcd labels at multiples of twelve

**Kernel checked locally.** Put $m=12g$. Quotient $4$ has step $3g$ and exterior gcd labels $6g,12g$. Send its left $6g$ slot to the original witness and reserve its three remaining side-and-gcd slots. Quotient $6$, with step $2g$, reserves only its left $6g$ slot and sends all other exterior assignments to their witnesses. The free assignments are disjoint across the classes because the side and gcd are determined by the actual exterior site. Within either class, equality of the side and gcd implies equality of the row by hull privacy. If both exterior classes occur, the five interior sites at offsets $2g,3g,6g,9g,10g$ pay for all four reserved exterior slots and one additional interior slot. The midpoint $6g$ is common to the two runs and is essential to this allocation. [Local Lean count](Cutoff820/TwelveGap.lean)

**Kernel checked at gap twelve.** An interior obstruction in quotient $3$ has its defective triple at offsets $0,4g,6g$. A row with positive run of step $2g$ contains that triple, so privacy excludes coexistence. At gap twelve the only possible interior prime obstruction has smaller prime $2$ and larger prime $3$, and its scale is $1$ or $2$. With a step-two run present, the second scale is excluded and the first uses the offset ten. Without a step-two run, quotient $4$ can free both gcd-six slots and pay for its gcd-twelve slots with offsets three and nine. Quotient $3$ frees its left gcd-twelve slot, pays for its right slot at offset four and for its interior obstruction at offset eight. Quotient $2$ reserves its left slot at offset six. The case distinction ensures that the reserved sites are disjoint and that every pair of free slots with a common side and gcd has comparable steps. After deleting the private third sites for rows defective through the anchor pair, the routing gives the exact bound $|U|-2$ on arbitrary retained boards. Lean checks only the finite routing rules, independently of the size of the board and without enumerating families. [Routing and fixed-pair theorem](Cutoff820/TwelveGap.lean)

**Kernel checked toward (14.8).** Partition the exclusive rows by their least contact with the opposite omitter, off the absent anchor. The retained board for contact $z$ also deletes all earlier sites of that omitter. At verified contact gaps this gives a term $n-3-j$ for contact index $j$ starting at zero. Summing improves the previous uniform $n-3$ cost per site, and the earlier small-omitter conclusion still follows. The contact estimate is still too large for a general scalar comparison. With a single contact list of size approximately $n/2$, the sum of these ceilings is asymptotic to $3n^2/8$, whereas the target crooked-row term is asymptotic to $n^2/12$. A further use of compatibility or a joint charge with the genuine stock is needed. [Ordered contact bound](Cutoff820/LargeExclusiveSplit.lean)

**Open.** At general multiples of twelve, additional quotient classes can compete for exterior sites and interior reserves. The isolated quotient-$4$ and quotient-$6$ repair alone gives no global assignment for them. The archived arithmetic for (14.8) still needs a family-level argument that incorporates the long genuine AP stock and covers large omitters and unrestricted contact gaps. The primary PDF remained inaccessible.


## Separating scaled twelve-site charges from other quotient classes

**Kernel checked.** The genuine AP stock bound now works at any prescribed minimum size. For each step, all progressions share a common site. Move one unit of endpoint capacity from the longer side to the shorter side. The displaced endpoint pair $(i,b)$ goes to $(a+1,b-a-1+i)$, preserving its span. The retained pairs and displaced pairs use distinct first coordinates. Iterating balances the rectangle. Summing with minimum span eight gives exactly the balanced length-nine stock $G_9(n)$ used in the archived arithmetic. [Genuine AP stock](Cutoff820/GenuineStock.lean)

**Kernel checked.** At gap $12g$, put rows whose selected step $d$ is divisible by $g$ on the scaled twelve-site routing. This is exactly the collection of quotient classes $b=(v-u)/d$ dividing $12$. The normalized routing allows an additional quotient-twelve interior obstruction, paid at offset $g$. Its charged sites, inside or outside, have offset divisible by $g$. The remaining rows can use their own totient reserves: the gcd of the offset with the gap is $d$, so their primitive sites lie off the scaled routing. The combined theorem requires enough primitive sites to pay for all interior and exterior slots of every remaining class. At gap $24$, the full paid reserve test can fail already at quotient $24$, since the exterior demand is $14$ and the totient is $8$. Extra free assignments or compatibility constraints are needed for such gaps. [Separated reserve theorem](Cutoff820/ExteriorReserves.lean) · [Scaled routing](Cutoff820/TwelveGap.lean)

**Kernel checked for an infinite class of larger gaps.** At gap $12p^k$ with $p\ge47$ prime, every quotient outside the scaled routing has the form $ap^j$, where $a\mid12$ and $j\ge1$. Its divisor count is at most $6(j+1)$ and its prime-slot demand is at most $1+(p-1)/2$. Its totient is at least $p^{j-1}(p-1)$. The comparison starts at $j=1$ because $23+(p-1)/2\le p-1$, and remains valid as the demand rises by at most twelve while the capacity multiplies by $p$. The threshold is sufficient for this uniform estimate. [Mixed-quotient arithmetic](Cutoff820/OddGapCapacity.lean)

**Family-level (14.8) with short omitters.** Lean combines the balanced $G_9(n)$ stock, the 84 short genuine rows, the exact common crooked count, and the ordered exclusive contact estimate into one bound for the actual family. It proves the archived family-level inequality for $n\ge820$ if the common anchor gap and all contact gaps are verified and $12((|B|-1)+(|C|-1))\le n$ for the two opposite-anchor omitters. The general combination with ordered-contact budgets also applies without that size bound, with the two computed budgets in place of the archived quotient. [Family-level bounds](Cutoff820/LargeExclusiveSplit.lean)

**Scope of the crooked term.** Ordered contacts alone can exceed the archived allowance when an omitter is large, even if all contact gaps satisfy the fixed-pair bound. The length-nine genuine stock can be combined with the ordered contact count, but its independent upper bound does not force the required deficit in the crooked count. A general proof still needs a compatibility constraint that saves slots across the exclusive families, or a joint bound that recovers a saving from the actual genuine rows.


## Uniform scalar comparison at 820 in Lean

For each balanced residue line, increasing the minimum span from two to eight removes the endpoint pairs with sums from two through seven. At span budget at least fourteen this removes 33 positions. The smaller budgets give the finite increment list $(1,2,3,3,4,4,4,3,3,2,2,1,1)$. Summing over the steps exchanges each increment at index $k$ for $\lfloor(n-1)/k\rfloor$ repetitions. The integer lower estimate with coefficients $\lfloor1000c_k/k\rfloor$ yields $G_9(n)+5n\le G_3(n)$ for every $n\ge820$. [Lean stock comparison](Cutoff820/GenuineStock.lean)

The archived crooked quotient is at most $n^2/12+n+13$. Combine that with the checked length-nine saving, the genuine AP logarithmic envelope, and $\log(410)\le61/10$. The resulting uniform scalar comparison composes with the family-level (14.8) theorem to exclude counterexamples for every $n\ge820$ in the branch with both exclusive minima at least nine, verified anchor and contact gaps, and $12((|B|-1)+(|C|-1))\le n$. The general cutoff still needs the unrestricted structural estimates. [Lean exclusion](Cutoff820/LargeExclusiveSplit.lean)


## Three-point short core and two-point transversals without gap restrictions

Count the crooked rows through one center by a hitting catalogue and an exceptional catalogue. If a defective triple through the center meets the prescribed contact set, its pair off the center is private and is counted by the contact set times the ground. Otherwise the owner has a private pair with one of the divisible or prime-obstruction shapes. The existing reciprocal-prime and harmonic estimates bound the whole exception catalogue by $n^2/46$ for $n\ge820$. For this uniform comparison, put $z=\sqrt{n/820}$. The bound $\log820\le7$ and $\log z\le z-1$ give $\log n\le7z$, and $1\le z\le z^2$ handles the linear harmonic term.

For a two-point transversal, count all crooked rows through the first anchor together, including the common rows. Count the remaining rows at the second anchor against its omitter with the first anchor deleted. This uses two exception catalogues in total and no fixed-pair hypotheses. It gives the cutoff comparison when $30((|B|-1)+(|C|-1))\le n$, without an exclusive minimum-size hypothesis.

For a transversal $W$ with at most three sites, if every site of $W$ has an omitter of size at most three, summing the rooted estimate bounds the crooked stock by $9n+3n^2/46$. Genuine rows of size below three contribute at most $3n$ and the other genuine APs use the usual stock. The scalar comparison holds for all $n\ge820$. In particular, any counterexample at these orders has a point belonging to every member of size at most three. This closes the empty $H_3$ branch independently of the unrestricted fixed-pair estimate. Larger opposite omitters, the remaining concentration branches, and the structural inputs to the short-core certificate still need proofs. [Kernel-checked exclusions](Cutoff820/LargeExclusiveSplit.lean)


## Interval intersections and nonempty short cores at 820

The two-point transversal can be counted without a small-omitter hypothesis when the intersections within each exclusive class are intervals. Every crooked row in an exclusive class contains its anchor and has a private outlier from the interval component through that anchor. This gives at most $n$ crooked rows in each exclusive class. The rows containing both anchors use the singleton contact catalogue, which costs at most $n+n^2/46$ with no restriction on the gap. Adding the genuine AP count and the two-point bound on rows of size below three fits $\binom n2+1$ at every $n\ge820$. If only the class containing $v$ and omitting $u$ has interval intersections, a single omitter of $u$ of size at most $n/20$ suffices. Its other-anchor omitter has no size restriction. The existing near-star theorem separately applies if at one point every omitter has size at least $n-\lfloor(3n+2)/10\rfloor$.

In the common-pair short-core case, more than $\lceil n/2\rceil$ third-site labels force every row avoiding **both** anchors to contain the whole label set. The long-label interval argument bounds their crooked count by $n$. A row containing just one anchor can already meet all the triples at that anchor, so the same conclusion about its label set does not follow. The combined exclusion applies if the exclusive classes have interval intersections, including the case when there are no single-anchor rows. [Lean interval and label bounds](Cutoff820/LargeExclusiveSplit.lean)

For a transversal of at most three points, the rooted exception estimate improves to $n^2/48$ per point. Use $\log820\le27/4$ and the same square-root normalization as before, with coefficient $(27/2+(131/50)^2/2)/820<1/48$. The ordinary contact contribution is at most $n$ times the combined size of the chosen omitters. With combined size at most eleven the genuine and crooked counts satisfy the cutoff comparison uniformly. This applies to some nonempty $H_3$ configurations because an individual witness may have more than three sites. [Lean budget](Cutoff820/LargeExclusiveSplit.lean)

For example, take triples through $1$ with four disjoint leaf pairs $23,45,67,89$ and add $\{2,4,6,8\}$, $\{2,5,7,9\}$ and $\{3,4,6,9\}$. Their pairwise intersections have size one or two. The short core is $\{1\}$ and there is no two-point transversal. The triple $\{1,4,5\}$ is a transversal with omitter sizes $4,3,3$. Since any transversal of at most three points must contain $1$, the earlier requirement of a short omitter at each transversal point does not apply. This small example only demonstrates the scope of the structural hypothesis.

The middle two-point regime without interval intersections and the other nonempty short-core configurations still need structural bounds. The primary preprint remained inaccessible.


## Cross contacts and the singleton and pair short cores

For opposite-anchor omitters $B,D$, any exclusive row that misses $(B\cap D)\setminus\{v\}$ must take contacts in both differences $B\setminus D$ and $D\setminus B$. A contact pair $(x,y)$ can be paid once if every AP containing $u,x,y$ also contains the absent anchor $v$. Two exclusive rows owning that pair would have a genuine intersection containing the three sites and hence $v$. Membership of $v$ in the hull of the three sites is one sufficient test. Contacts that cannot be paid this way can instead be covered by a direct hitting set.

In the two-root count, include the second anchor in the first root's direct hitting set to count the common crooked rows too. Let $H,K$ be the direct hitting sets and $Q,R$ the two prescribed catalogues of forced cross contacts. The sufficient budget is $30((|H|-1+|K|)n+|Q|+|R|)\le n^2$. The two rooted exception pools together cost at most $n^2/24$. The proof does not require convex intersections. As a diagnostic, four 24-site rows on a board of size 820 can have noninterval intersections in both exclusive classes, with the displayed budget $270000\le672400$. Choose anchors 410 and 411, use twenty prime offsets between 121 and 400 for each left wing, and choose disjoint right wings with offsets below 50. The markers 600 and 601 are the shared sites off the respective anchors, and four distinct markers 602 through 605 give singleton intersections between opposite classes. The large prime offsets are coprime to the small right offsets, so those cross contacts force the absent anchor. This checks that the condition permits the intended geometry. [Lean contact bounds](Cutoff820/LargeExclusiveSplit.lean)

For a singleton triple core, delete the common point from the triples. Either two link edges are disjoint or the links contain a triangle. In the latter case, start with edge $xy$ and take edges missing $x$ and $y$. In the absence of disjoint edges the first has form $yz$, while the second must be $xz$. An omitter of the root covers a cross pair in the matching case or an edge of the triangle. Four checked fixed-pair budgets suffice if the root has an omitter of size at most $n/20$. There is also a gap-free bound when the root has an omitter of size at most $n/115$. A chosen short row supplies at most two further roots after removing the central point. Their short omitters give contact sets of size at most two once the central point is deleted, so the central omitters cost at most $4n+2n^2/48$.

For the common-pair short core, two labelled triples force their two distinct labels into every row avoiding both anchors. The two rooted classes cost at most $(|B|+|D|)n+2n^2/48$ using opposite omitters $B,D$. The remaining class costs at most $n$ when the label gap is verified, or $n+n^2/48$ by a singleton-contact estimate at arbitrary label gaps. This yields the cutoff comparison if $30(|B|+|D|)\le n$ in the checked-gap case, or $80(|B|+|D|)\le n$ without gap restrictions. [Lean short-core bounds](Cutoff820/LargeExclusiveSplit.lean)

The points at which a contact pair fails to force the absent anchor can still produce large uncovered wing rectangles. No unrestricted bound on these rectangles or on the remaining short-core cases has been proved.


## Span and residue failures of cross contacts

**Kernel checked.** For a rooted contact triple $u,x,y$, write $g=|u-v|$ for the gap to the absent anchor and $d=\gcd(|u-x|,|u-y|)$. If the span contains $v$ and $d\mid g$, then every AP containing the triple contains $v$. Its step divides both offsets and hence divides $d$ and $g$. A failing contact lies in the rectangle of sites strictly on the root's side of $v$, or in the rectangle of sites whose offsets are both divisible by an obstruction $e\nmid g$. The rectangles for divisibility-minimal obstructions suffice. In prime-factor terms those obstructions are the powers $p^{\nu_p(g)+1}$ within the allowed offset range when $g>0$. Every bad divisor exceeds the valuation of $g$ at some prime, and every proper divisor of this first exceeding prime power divides $g$. The Lean bound uses the divisibility-minimal definition directly. Count the rectangle areas for a pair bound or cover each rectangle by its smaller side for a direct hitting bound. For windows straddling both anchors, the span rectangle disappears and the bounds on the side counts are $\lfloor l/e\rfloor,\lfloor r/e\rfloor$. [Straddling bounds](Cutoff820/CrossContactGeometry/Bounds.lean) · [Unordered contacts and two-point reduction](Cutoff820/CrossContactGeometry/Unoriented.lean)

**Open implication.** The two-point exclusion charges the common sites of each pair of omitters, the direct cover above, and the forced contact pairs. It applies whenever their budget fits. Admissibility alone does not force that budget. On $[820]$, take roots 410 and 411 and four rows
$\{411\}\cup[1,40]$, $\{411\}\cup[41,80]$,
$\{410,1,41\}\cup[700,739]$, and $\{410,2,42\}\cup[740,779]$.
All six intersections are singletons. At each root there is a $40$-by-$40$ cross block entirely on the root's side of the absent anchor. An interval containing the three sites witnesses failure, so a direct cover needs at least 40 vertices at each root. The resulting $30\cdot80\cdot820$ exceeds $820^2$ before forced pairs are charged. This is a four-row family. A uniform exclusion needs a stronger use of near-extremal cardinality or a different count for these outside-span contacts.

**Kernel checked.** For the singleton short core, a scaled exception estimate gives at most $n^2/73$ private exception slots per root for $n\ge1350$. Fix a short row through the core and short omitters for its other sites. If a central omitter $B$ satisfies $400|B|^2\le729n$, admissibility and the rooted count give at most $|B|n+4n+3n^2/73$ crooked rows. Adding the genuine AP and short-row stocks closes this branch at 1350 with arbitrary leaf gaps. The budget at the bottom of the desired range and the case of a central omitter exceeding the square-root bound remain open. [Lean short-core bound](Cutoff820/LargeExclusiveSplit.lean)


## Genuine stock losses and the finite singleton window

**Kernel checked.** Fix a subfamily of genuine intervals. Pairwise intersection gives a common point, for example the largest left endpoint. If a family member lies in $[\ell,r]$, every genuine interval meets $[\ell,r]$. Clamping the common point to $[\ell,r]$ therefore gives another common point. At a clamped point $c$ the endpoint pairs lie in a rectangle of size $c(n+1-c)$. The loss from the usual step-one stock can be charged against the direct cover for outside-span contacts while retaining the balanced stock bounds at every other step. An enclosure in either outer third saves at least $\lfloor n^2/40\rfloor$ for $n\ge820$.

A diagnostic at $n=820$ uses roots $u=220$, $v=221$. Split the first fifteen primes and the next fifteen primes into groups $P,Q$. Take $B=\{v\}\cup(u-P)$ and $D=\{v\}\cup(u-Q)$. The two other rows contain $u$, the positive offsets to the right of $v$ from one of the two prime groups, and one marker each from $u-P$ and $u-Q$. Use the first marker from each list in the first row and the second in the other row. All six intersections are singletons, and $B$ lies in the first third. The direct covers have costs 15 and 19, and the forced-pair product bounds are 225 and 289. The total contact charge 28394 exceeds the previous ceiling $820^2/30$. The exact stock comparison with the outer-third saving allows a contact charge of $43289+1/3$. This example checks applicability beyond the previous scalar budget and has four members.

**Kernel checked for the exact floor bound.** For the finite singleton-core window, the two side lengths of a root sum to $n-1$. In each slot catalogue the sum of the floors from the two sides is bounded by the floor of the sum. For divisible offsets the bound is $2\sum_{k=2}^{n}\lfloor(n-1)/k\rfloor$. For prime pairs use $\sum_{p<q}\lfloor(n-1)/(pq)\rfloor$. On $n\le1349$ the nonzero terms have $p\le36$, $q\le674$, $pq\le1348$. Rounding $10000/(pq)$ up gives an integer sum 16956, bounded by 17000. Thus the prime-pair count is at most $\lfloor17(n-1)/10\rfloor$. The scalar block comparisons use only these arithmetic catalogues and the genuine stock. With a short row of size at most $t\in\{2,3\}$, the comparison uses $G(n)+(|B|+3t-2)n+tE(n)$ against $\binom n2+1+L$. This form permits an omitter larger than the square-root cap whenever the measured stock loss $L$ leaves enough capacity. For example, at 820 the arithmetic with an outer-third loss allows a central omitter of size 42 with a three-site short row.

Independent integer arithmetic gives the following candidate windows. The scalar budgets hold with a two-site short row through the singleton core throughout $820\le n<1350$, and with a three-site short row for $1088\le n<1350$, under the square-root central omitter bound $400|B|^2\le729n$ and short leaf omitters. In the lower range the three-site comparison with the same omitter size holds with the outer-third stock saving. The minimum margins in these three integer comparisons are respectively 336, 78, and 3690 rows, attained at 821, 1093, and 821. The comparisons still leave the lower three-site range without an enclosure or another stock loss. Larger central omitters beyond the square-root bound and the unrestricted two-point case remain open.

**Proved on paper for general holes.** The interval-stock saving can use a hole in a member. Let \(B\) be a member, and let \(c\) be a common point of the genuine intervals under consideration. If \(c\in B\), the stock is at most \(c(n+1-c)\). If all of \(B\) lies on one side of \(c\), clamp \(c\) to the nearest point of \(B\). Otherwise let \(l<c<r\) be the consecutive points of \(B\) around \(c\). Every counted interval starts at or before \(l\), or ends at or after \(r\). Make the two classes disjoint by using the latter condition only when its start exceeds \(l\). The endpoint count is then at most
\[
l(n+1-c)+(c-l)(n+1-r).
\]
This is affine in \(c\) on \([l,r]\). Its endpoint values are \(l(n+1-l)\) and \(r(n+1-r)\), so the count is at most \(\max_{x\in B}x(n+1-x)\) in all cases. In particular a member can earn the same genuine stock saving by avoiding the middle third while occupying both outer thirds. The reduction from unresolved contact configurations to the existence of such a member remains open.


## Finite exception certificate and middle-third holes

**Kernel checked.** The reduced exception bound replaces the costly prime-pair product calculation with a small trial-divisor sieve. A prime passes the tests for divisors $2,3,5,7,11,13,17,19,23$, so summing over the sieve gives an upper bound. The rounded reciprocal calculation is performed on lists of natural numbers in the kernel. This proves the coefficient $17/10$ for the prime-pair floor contribution on $n\le1349$. [Lean certificate](Cutoff820/ShortCore820/ReducedException.lean)

**Kernel checked.** The symmetric central hole calculation uses the common point $c$ of the genuine intervals. If $l<c<n+1-l$, each interval either starts at or before $l$, or starts after $l$ and ends at or beyond $n+1-l$. The two endpoint rectangles together have $l(n+1-c)+(c-l)l=l(n+1-l)$ slots. For a common point outside the hole its single endpoint rectangle suffices. At $l=\lfloor n/3\rfloor$ this gives the same $\lfloor n^2/40\rfloor$ loss even when the member has sites in both outer thirds. [Lean stock bound](Cutoff820/CrossContactGeometry/IntervalStock.lean)

**Scope diagnostic.** On $[820]$, take the triples $\{409,410,411\}$, $\{409,410,412\}$, $\{410,411,412\}$ and the omitter $\{408,409,411,412\}$. All distinct intersections have size two, the short core is $\{410\}$, and the omitter meets the square-root cap. Every member lies entirely in the middle third. Thus a middle-third hole cannot be deduced from admissibility, a singleton short core, and the omitter cap alone. This four-member example leaves open whether near-extremal cardinality forces a suitable stock loss by some other mechanism.

**Proved on paper, Lean obligation.** There is a second route around the enclosure assumption in the triangle-link case. Suppose the three leaf sites have mixed parity, the chosen central omitter obeys the square-root cap, and every two-site member contains the core. A crooked core omitter must cover one of the three leaf pairs. Two of the gaps are odd and each of those pairs costs at most \(n\) by the verified fixed-pair theorem. The third pair costs at most \(n+E\) by the arbitrary-board fixed-pair theorem with exceptions. The crooked rows through the core cost at most \(|B|n+E\), and the two-site members cost at most \(|B|\). Thus the total count is at most \(G(n)+(|B|+3)n+2E+|B|\), which fits the two-site scalar budget \(G(n)+(|B|+4)n+2E\). This uses no stock loss or checked gap hypothesis on the even pair. The matching links and triangles with all leaves of the same parity require a different estimate to get a uniform 820 proof.

**Kernel checked.** The finite family inequality now accepts a stock loss $L$ directly. With short row size at most $t\in\{2,3\}$ and the short leaf omitter hypotheses, it proves $|F|+L\le G(n)+(|B|+3t-2)n+tE(n)$ for $n<1350$. This combines the exact reduced exception estimate with the genuine and crooked stock counts. The individual window endpoints enter only in the scalar comparison. [Lean family bound](Cutoff820/ShortCore820/FiniteCount.lean)

**Proved on paper, Lean obligation.** Bracketing short links give another stock-loss mechanism. Suppose one short member through $c$ has all its other sites below $c$, and another has all its other sites above $c$. Every genuine interval contains $c$, since an interval entirely on either side would miss one of those members. If an omitter $B$ has no site strictly between $l$ and $r$, where $l<c<r$, the intervals starting in $(l,c]$ and ending in $[c,r)$ all miss $B$. Thus the unit-step stock is bounded by $c(n+1-c)-(c-l)(r-c)$. The hole is centered on the short core in this argument, so it can supply a stock loss without avoiding the middle third of the board. The hypotheses do not follow for arbitrary matching links.

**Open refinement.** The prime branch of right_anchor_exception_or_hit supplies \(gpq\mid |b-c|\) for the actual contact \(b\). The global exception-slot bound retains the weaker side-length condition. Keeping the contact gives at most \(\sum_{p<q,\ pq\mid |b-c|}\tau(|b-c|/(pq))\) prime slots for that contact, with the side determined by its position relative to the root. An independent arithmetic check gives maximum 73 for gaps up to 1348, attained at 1260. This can cut the prime exceptions for the two short leaf omitters. The divisible-offset part still needs a sharper bound to close the earliest no-hole window.

**Kernel checked.** The arithmetic certificate verifies a proposed square root, each floor quotient in a short table, and the corresponding stock and exception totals. Above the square-root index, equal quotients occupy consecutive denominator intervals. The checker uses this partition to recover the exact sums. The witness macro performs only untrusted data generation. Lean establishes correctness by multiplication inequalities and literal checks. The arithmetic groups are built separately to control memory. [Certificate soundness](Cutoff820/ShortCore820/ArithmeticCertificateCore.lean)


## Divisor chains and arbitrary gaps at 820

**Kernel checked.** Let \(m=v-u>0\) and \(D(m)=\sum_{g\mid m}\tau(g)\). On any retained board \(U\) containing the anchors, the number of crooked rows through both is at most
\[
|U|-2+2D(m).
\]
Remove the rows with no defective triple through the pair and whose full runs are closed under gcd. Every other row either has a pair defect or has two full runs witnessing failure of gcd closure. The earlier incomparable-run theorem counts these remaining rows in \(|U|-2\) slots. Each removed row has an exterior witness at \(z\), of step \(d\), with \(d\mid g\mid m\) for \(g=\gcd(m,|z-u|)\). Equal side, step and gcd force equal owners by the exterior privacy lemma. This gives two copies of the chain set and permits all incomparable steps. [Fixed-pair proof](Cutoff820/DivisorBudget/FixedPair.lean)

**Kernel checked.** \(D\) is multiplicative by the divisor sum formula. For \(p^k\) it equals \((k+1)(k+2)/2\). The ratio \(D(p^k)^2/p^k\) is nonincreasing from \(k=4\) onward since \((k+3)^2\le2(k+1)^2\). The five initial indices give respective upper bounds \(15,4,9/5,9/7\) at \(2,3,5,7\) and \(1\) for every larger prime. The product is at most 140. Consequently \(D(m)^2\le140m\). [Prime-power calculation](Cutoff820/DivisorBudget/TripleDivisor.lean)

**Kernel checked.** For each residue class modulo a step, suppose some family member misses that class. Then no genuine progression in the family uses the step. This saves the entire contribution of each such step. The modulo-three loss pays for the rooted-pair count for \(820\le n<1350\) with the square-root central omitter bound. The short-span criterion follows by uniqueness of a representative of a residue in an interval of span less than the step. [Residue stock](Cutoff820/CrossContactGeometry/ResidueStock.lean) · [Window](Cutoff820/ShortCore820/ResidueWindow.lean)

**Disproved structural implication.** In the four-member example on sites 408 through 412 above, replace each site \(x\) by \(3(x-408)+400\). Every member then meets residue 1, all distinct intersections still have size two, the short core is a singleton, and the four-site omitter satisfies the square-root bound at 820. Admissibility and the size cap alone do not force the modulo-three hypothesis.

**Open.** The exact \(|U|-2\) bound for all gaps, the large-omitter and concentrated regimes, and the unrestricted two-point exclusion remain unresolved. The earlier numerical endpoint tables are outside the verified replay. The direct divisor argument needs no verification of those tables.

### Kernel-checked family counts from the chain bound

For \(m\le n\) and \(n\ge820\), the inequality \(144\cdot140n\le25n^2\) gives \(12D(m)\le5n\). Thus each fixed pair supports at most \(11n/6\) crooked rows. This estimate holds at every gap and uses the original board coordinates.

For a singleton \(H_3=\{c\}\), choose a member \(W\) of size at most three through \(c\) and any omitter \(B\) of \(c\). Crooked rows through \(c\) cost at most \(|B|n+n^2/48\) by the rooted exception bound. Every crooked omitter of \(c\) meets a leaf \(x\) of \(W\), then a different leaf of a short member through \(c\) omitting \(x\). At most four ordered choices suffice. Every pair member contains \(c\), and its other site must belong to \(B\). With \(G\) the genuine stock for rows of size at least three,
\[
|F|\le G(n)+|B|+|B|n+n^2/48+44n/6.
\]
At \(|B|\le n/20\), the standard logarithmic upper bound for \(G\) and \(\log(n/2)\le51/10+n/820\) leave margin \(3485/6\) at 820. After dividing the margin by \(n\), the lower bound increases with \(n\). The hypothesis \(400|B|^2\le729n\) implies \(20|B|\le n\) in this range.

For any transversal \(W\) and omitters \(B_x\) of its sites, each row meets some \(x\in W\) and some \(y\in B_x\). For a fixed choice, apart from genuine rows already counted in \(G\), there are at most \(11n/6\) crooked rows and at most one pair member. The total budget \(\sum_{x\in W}|B_x|\le36\) gives \(|F|\le G(n)+66n+36\). With the same log estimate the margin at 820 is \(215/2\), and it increases thereafter. If \(H_s\) is empty every point has an omitter of size at most \(s\). In a counterexample each member \(A\), itself a transversal, therefore satisfies \(|A|s>36\). In particular \(H_6\) is nonempty.

**Kernel checked.** Let \(r,s\) be the first levels with core size at most one and zero respectively. For a counterexample choose \(c\in H_{s-1}\). The shortest omitter of \(c\) has size \(s\). The near-star theorem implies \(s+\lfloor(3n+2)/10\rfloor<n\), while nonempty \(H_6\) forces \(s>6\). For \(r\le3\), antitonicity gives \(H_3=\{c\}\) and \(20s>n\). The final Lean run for all four modules printed only propext, Classical.choice and Quot.sound. [Singleton bound](Cutoff820/DivisorBudget/Singleton.lean) · [Threshold reduction](Cutoff820/DivisorBudget/Core.lean)

**Open.** These necessary conditions leave the middle range of shortest omitter sizes and cores with several sites at level three. Even the numerical conditions allow \(n=820,r=3,s=42\) with minimum member size three. This is a feasible parameter tuple, with no claim of a realizing family. A full exclusion needs further structure.

### Shared sites and the first empty level

**Kernel checked.** Write \(H_k\) for the intersection of rows of size at most \(k\), and \(h=|H_k|\). Choose a row \(W\) of size \(w\le k\), a site \(c\in H_k\), and a row \(B\) of size \(b\) missing \(c\). Assume \(k\ge2\). For each other shared site \(x\) choose a row \(D_x\) missing it.

Split crooked rows missing \(c\) according to whether they meet \(H_k\). Those meeting it use a site \(x\) and another point from \(D_x\setminus\{c\}\). Those missing it must meet \(W\setminus H_k\). For each such first contact \(x\), some row of size at most \(k\) misses \(x\) and contains all of \(H_k\). The second contact therefore has at most \(k-h\) choices. In both classes the two contacts are distinct because the second witness omits the first point. Thus the fixed-pair multiplier is
\[
q=\sum_{x\in H_k\setminus\{c\}} |D_x\setminus\{c\}|+(w-h)(k-h).
\]
At the first level \(r\) with at most one shared site, take \(D_x\) of size at most \(r\). Choosing \(c\in H_{s-1}\) at the first empty level \(s\) makes the summands at most \(r-1\) if \(r<s\), and at most \(r\) if \(r=s\). This last distinction matters when several sites disappear together.

The scalar test uses \(b\le n/10\) and a genuine stock saving \(L\), possibly zero. The through-center crooked count is at most \(bn+E\), where the exception bound \(E\) uses the prime sieve through 1349 and \(n^2/73\) thereafter. Pair rows cost at most \(b\). Substituting the logarithmic genuine stock bound, the sufficient test is
\[
1000(6b+11q)n\le a(n)n+6000L,\quad
a(n)=\begin{cases}510n-111600&n<1350,\\442n-34200&n\ge1350.\end{cases}
\]
At 820 the allowance is 306600. A singleton at level three costs at most four pairs, so \(b=43\) passes. Two sites at level three cost at most six pairs if only one remains at level six, so \(b=40\) passes.

**Kernel checked.** [Weighted.lean](Cutoff820/CoreThreshold/Weighted.lean) proves the budget and its contrapositive simultaneously for every \(2\le k<s\) and \(W\) of size at most \(k\). A two-site \(H_3\) guarantees such a \(W\) at level three because otherwise the entire board survives. This gives \(a(n)<1000(6s+11r)\) for \(r<s\), and \(a(n)<1000(6s+11(r+1))\) for \(r=s\). Hence \(48s>n\) always in this case, and \(41s>2n\) for \(r\le6\). For a singleton \(H_3\), \(19s>n\) and from 1350 onward \(16s>n\). The earlier example \(s=42,r=3,n=820\) is therefore ruled out. With a singleton \(H_4\) and a member of size at most three, any member avoiding the middle third yields the stronger exclusion \(14b\le n\).

Lean 4.19.0 checked the two updated dependencies and the combined module with warnings treated as errors using existing local imports. The eleven axiom reports for the new module contain only propext, Classical.choice and Quot.sound. This was a targeted check, without a clean rebuild of the entire project.

**Open.** The numerical test alone permits \(n=820,r=3,s=44,w=3\) for \(H_3\) a singleton, and \(n=820,r=6,s=41,w=3\) for two sites at level three surviving through level five. These are parameter examples for the zero-saving test. Existence of families with these parameters is unknown.

### Exact rooted charges and missing intervals

**Checked estimates.** [Savings.lean](Cutoff820/CoreThreshold/Savings.lean) replaces the old \(bn\) count by the difference of two binomial coefficients. If \(X\) counts crooked members through the center, \(b\) is an omitter size and \(E\) is the slot exception bound, then
\[
 X+b\le \binom{n-1}2-\binom{n-1-b}2+b+E
       =bn-b(b+1)/2+E.
\]
Using \((b-11n/200)^2\ge0\) leaves at most \(0.945bn+121n^2/80000+E\). The harmonic estimate on \(2\le d\le n/2\) saves \(0.193\) against \(\log(n/2)\). For larger denominators the quotient is at most one, and is zero at \(n\). The prime term costs at most \(1.7n\). Thus \(E\le(2.32+2\log(n/2))n\) through 1349. An earlier calculation using 0.93 in place of 2.32 omitted part of the sum and was discarded. The genuine stock estimate saves a further \(n\) by retaining \(n-1\) in the quadratic term and applying the same harmonic estimate.

The revised [weighted test](Cutoff820/CoreThreshold/Weighted.lean) uses
\[
 (5670b+11000q)n\le a(n)n+6000L,\qquad
 a(n)=\begin{cases}501n-102720&820\le n<1350,\\433n-27600&n\ge1350.\end{cases}
\]
At \(n=820\) this gives 308100 before savings. It excludes \(s\le46\) for \(q=4\) and \(s\le42\) for \(q=6\). In particular it disposes of both parameter examples in the preceding entry.

**Independent of omitter size.** When \(H_k=\{c\}\), \(k\ge2\), and a row of size \(w\le k\) has \((w-1)(k-1)\le9\), a progression \(D\) through \(c\) of size at least \(47n/50\) excludes a counterexample. All pairs inside \(D\setminus\{c\}\) are unavailable for rooted crooked charges. The resulting bound \(50X\le3n^2\), at most \(99n/6\) crooked omitters, at most \(n\) pairs and the genuine stock suffice. This applies even if the core had several sites at earlier levels.

**Kernel-checked interval argument.** Let \(b\le3n/50\) be the shortest omitter size and let \(d\) be common to the intervals in a genuine subfamily. All endpoint pairs lie in \([1,d]\times[d,n]\). If either side has fewer than \(2b\) points, the rectangle already loses at least \(\binom b2\) against the balanced maximum. Otherwise choose \(0\le j<i<b\).

* If \(b\le c\le n+1-b\), omit the pair \((1+j,n-(i-1-j))\). Its interval contains \(c\) and has size \(n+1-i\), forbidden by the long rooted progression theorem.
* Otherwise omit \((d-j,d+(i-1-j))\). Its interval has size \(i<b\) and misses \(c\), contradicting minimality.

Each map is injective. Thus there are \(\binom b2\) missing pairs, with three already deducted by the genuine stock formula. Use \(L=\binom b2-3\) for \(b\ge3\). For the numerical comparison, \(2(205b)(12n)\le(205b)^2+(12n)^2\) bounds the quadratic saving from below. The sufficient ranges are \(205b\le12n\) for four pair choices, \(820b\le43n\) for six and \(820b\le37n\) for nine.

**Open.** At 820 the next singleton case \(s=49\) with four possible pair charges fails this test. The required excess over the zero-loss allowance is \(13730\cdot820=11258600\), while the guaranteed credit is \(6000(1176-3)=7038000\). This is a limitation of the bound. No counterexample family follows from these numbers. Multiple-site cores with later transitions and unrestricted omitter sizes also remain open.

**Verification.** [Corners.lean](Cutoff820/CoreThreshold/Corners.lean), Savings and Weighted compiled in order of dependency with existing imports, Lean 4.19.0, warnings as errors and asynchronous elaboration disabled. All 18 printed axiom checks list only propext, Classical.choice and Quot.sound. The complete endpoint remains unproved.

### Opposite intervals and three short progression steps

**Kernel checked.** The [new argument](Cutoff820/CoreThreshold/Opposite.lean) has two estimates, depending on the number \(q\) of fixed pairs needed to cover the crooked rows missing \(c\). A candidate counterexample first has all rows of size below \(z\) through \(c\), by the zero-loss weighted bound. Use \(z=44\) for \(q\le5\) and \(z=37\) for \(q\le9\).

If \(c\) lies in the first or last \(\lfloor17n/100\rfloor\) sites, consider progressions of step \(d\in\{1,2,3\}\). All progressions with the same step have a common site \(u\), by maximality of the left endpoint and pairwise intersection. Their endpoint distances from \(u\), measured in steps, give an injective map into a rectangle. If \(u\) is in the middle third, each short progression through \(u\) has span at most \(43d\), too short to reach \(c\). The missing endpoint triangle has \(\binom z2\) pairs. Otherwise the side lengths differ by at least 62 and the loss from imbalance suffices. Subtracting the three pairs already excluded gives a saving of \(\binom z2-3\) per step.

For an interior \(c\), consider the intervals \([p+1,n-t]\) and \([t+1,n-p]\). If each is contained in a genuine progression through \(c\), any pair charged by a crooked row through \(c\) either has an endpoint among the \(2p\) extreme sites or joins opposite fringes. Consequently there are at most \(2pn+(t-p)^2\) such rows. This bound and the \(11qn/6\) crooked avoiders contradict the required size with the parameters below. Otherwise a rectangle of \((p+1)(t+1)\) interval endpoint pairs is unavailable, unless the imbalance of the entire rectangle already gives the loss.

| Pair bound | \(p\) | \(t\) | Uniform stock saving |
|---|---|---|---|
| \(q\le5\) | \(\lfloor 3n/125\rfloor\) | \(\lfloor n/6\rfloor\) | 2737 |
| \(q\le9\) | \(\lfloor n/50\rfloor\) | \(\lfloor 7n/50\rfloor\) | 1952 |

The two savings are alternatives. Neither is added to the earlier interval triangle, since the absent endpoint choices can overlap. No family enumeration is used.

For any \(H_k\ni c\) with \(k\ge2\), \(H_r=\{c\}\), \(h=|H_k|\), and row size \(w\le k\), take \(q=(h-1)(r-1)+(w-h)(k-h)\). The family bound follows for an omitter of size \(b\) if
\[
820(5670b+11000q)\le
\begin{cases}
328000n & q\le5,\\
322300n & 6\le q\le9 .
\end{cases}
\]
At 820 the singleton level-three case \(q=4\) now excludes \(b=49,50\). For \(|H_3|=2\), there must be a member of size at most three, and \(q\le r\) by taking \(k=3\). For \(r=4,5,6,7,8,9\) the respective excluded maxima are \(50,48,45,43,41,39\). For \(|H_3|=3\), the same choice gives \(q=2(r-1)\), covering \(r=4,5\) up to \(45,41\) respectively. Any singleton at level four guarantees a row of size at most four, so even without a triple the nine-pair bound excludes \(b\le39\).

**Verification.** The combined Opposite module passed a local Lean check with existing dependencies, asynchronous elaboration disabled and warnings as errors. All six printed axiom reports list only propext, Classical.choice and Quot.sound. The two peripheral and interior losses are proved directly from admissibility and the displayed core conditions.

**Open.** For \(n=820,b=51,q=4\) the required credit in the weighted inequality is \(20557400\), whereas \(6000\cdot2737=16422000\). The sufficient inequality therefore leaves a gap of \(4135400\) in scaled units, equivalent to 690 additional missing progressions after rounding up. This parameter test does not establish existence of any counterexample. Larger omitters and configurations requiring more than nine contact pairs remain unresolved in general.

## Exact stock at the lower end of the window

**Proved.** For \(820\le n<860\), let \(G\) denote the genuine progression stock and \(E\) the reduced upper bound for exception slots. [Certificate](Cutoff820/CoreThreshold/Certificate.lean) verifies explicit quotient witnesses for 40 board sizes. [Floor](Cutoff820/CoreThreshold/Floor.lean) identifies the sums and proves
\[
240000(G+E)+363n^2+40\cdot327500n\le240000(\tbinom n2+1).
\]
This checks scalar arithmetic only. No families are enumerated. The [weighted count](Cutoff820/CoreThreshold/Weighted.lean) can therefore use the larger of \(327500\) and \(501n-102720\) below 1350. The latter already dominates at 859. Above this range the earlier formula is unchanged.

In [Opposite](Cutoff820/CoreThreshold/Opposite.lean), put \(a=5670b+11000q\). The previous scaled conditions still suffice. In addition \(a\le346500\) suffices for \(q\le5\), and \(a\le341100\) for \(q\le9\). For the short window this follows from \(19000\cdot859\le6000\cdot2737\) and \(13600\cdot859\le6000\cdot1952\). The longer window uses \(n^2+860^2\ge1720n\) and the linear allowance.

At 820, \(G=278835,\ E=11010\). With \(b=51,q=4\), the allowance increases from 308100 to 327500. The old shortfall of 4135400 becomes a surplus of 11772600 in scaled units. The same missing-progression credit 2737 now suffices through 53. For \(H_4\) singleton the nine-pair bound excludes through 42.

**Open.** At \(b=54,q=4,n=820\) the sufficient inequality still needs \(2175600/6000=362.6\) progression units. Even retaining the quadratic term gives \(G+E+bn-b(b+1)/2+44n/6-2737=335916+1/3\), above the target 335791. A possible route is to retain the prime-pair floor sum in place of \(17(n-1)/10\). A separate numerical check gives 1161 instead of 1392 at 820, which would suffice with the quadratic term there. This refinement has not been formalized. Failure of the current bound gives no counterexample. The full cutoff is open.

**Shared cores.** The verified theorem shared_three_thresholds extracts the two first levels \(r,s\) directly from a putative counterexample, allowing \(r=s\). A two-site \(H_3\) requires \(s\ge19\) in general and \(s\ge54,52,49,47,45,43\) for \(r=4,5,6,7,8,9\) respectively. A three-site \(H_3\) requires \(s\ge13\) and, for \(r=4,5\), at least 49 and 45 respectively.

## Quadratic charge and short divisor chains

**Proved.** [TripleDivisor](Cutoff820/DivisorBudget/TripleDivisor.lean) proves \(D(m)\le280\) for \(m<840\). Retaining the divisibility factors gives \(D(m)^2\le78m\) if any of 2, 3, 5 is absent. With all three present and 7 absent the coefficient is 108, sufficient up to 720. The larger multiples 750, 780, 810 factor into coprime parts. With 7 present too, the remaining high value 630 factors as \(63\cdot10\). Below it the bound \(140m\) suffices for multiples of 210.

[SharpLeaf](Cutoff820/CoreThreshold/SharpLeaf.lean) uses at most four fixed pairs, each costing at most \(n+558\) for \(820\le n<840\). For \(840\le n<886\) use the previous \(11n/6\) per pair. The exact charge for the rooted crooked rows together with the pairs is at most \(E+an-a(a+1)/2\) when the omitter has size at most \(a\le n-2\). The certificate now checks all 66 sizes from 820 through 885 with \(a=54+\lfloor(n-820)/16\rfloor\). The previously proved scaled bound covers \(b\le54\) for \(n\ge886\). The argument keeps the original prime estimate.

**Verification.** Targeted Lean checks of TripleDivisor, Certificate, Floor, Weighted, Corners, Opposite and SharpLeaf passed with warnings treated as errors and asynchronous elaboration disabled. The final theorem singleton_three_leaf and the shared-core results report only propext, Classical.choice and Quot.sound. This was an incremental check with existing dependencies. No full clean project rebuild was run.

**Open.** With singleton \(H_3\) at 820 the bound at 54 is 335415 against 335791. At 55 it is 336180, leaving a gap of 389. At 821 the gap at 55 is 542. The slot count in exterior_chain_bound includes \(d=g\) despite the strict witness inequality. A further possible restriction is \(g\le n-1-m\) for exterior witnesses, since the gcd divides the positive distance to the nearer endpoint of the anchor interval. A numerical exploration of the restricted chain sum gives a maximum of 156 at gap 360 for boards 820, 821 and 839. This is a candidate upper bound only, pending formalization. Neither larger omitters nor arbitrary shared cores are excluded.

## Strict exterior witnesses and five-contact bounds

**Proved.** Fix anchors \(u<v\), \(m=v-u\). For a nondefective row with gcd-closed runs, an exterior witness \(z\) gives \(g=\gcd(m,|z-u|)\) and a positive step \(d\mid g\) with \(d<g\). To the left, \(g\mid u-z\). To the right, \(g\mid (z-u)-m=z-v\). Thus \(g+m<n\) on either side. The same-side uniqueness argument remains applicable after removing the impossible slots. The count on an arbitrary retained board \(U\) is at most
\[
|U|-2+2\sum_{g\mid m,\ g+m<n}(\tau(g)-1).
\]
The [kernel calculation](Cutoff820/CoreThreshold/StrictScalar.lean) checks 90 blocks of ten possible gaps, including the unused value zero. No families are enumerated. The sum is at most 156 for \(n\le900\), giving the [fixed-pair bound](Cutoff820/CoreThreshold/StrictPair.lean) \(n+310\) on the whole board. The family proof uses the usual \(11n/6\) for larger boards. This closes the former gap of 389 at \(s=55\) with a saving of \(4(558-310)=992\) at 820, before the next two refinements.

**Further proved savings.** For \(820\le n\le821\), [SmallPrime](Cutoff820/CoreThreshold/SmallPrime.lean) checks a trial-divisor superset of the contributing prime products, summing integer quotients with numerator 820. Its sum is at most 1164, saving 228 against the earlier estimate. For at most five contact pairs, the opposite blocks with widths 20 and 134 give area 2835, sufficient for loss 2829 after allowing three slots. The cost bound follows from \(1000(40n+114^2)\le69n^2\) at \(n\ge820\). The peripheral estimate at \(z=44\) gives exactly \(3(\binom{44}{2}-3)=2829\).

For \(820\le n<886\), the [certificate](Cutoff820/CoreThreshold/Certificate.lean) and [floor identities](Cutoff820/CoreThreshold/Floor.lean) give, with \(a=56+\lfloor(n-820)/14\rfloor\), \(P=228\) through 821 and \(P=0\) afterwards,
\[
G+E-P+an-a(a+1)/2+4(n+310)-2829\le\binom n2+1.
\]
[SharpLeaf](Cutoff820/CoreThreshold/SharpLeaf.lean) uses monotonicity of the quadratic charge. Reducing \(a\) by two frees \(2n-2a+1\), enough for a fifth contact. Above the certificate window the four- and five-contact caps 56 and 54 follow by analytic comparison. The [general price calculation](Cutoff820/CoreThreshold/StrictCore.lean) for six through nine contacts checks the endpoints of an affine inequality below 901 and uses the quadratic allowance thereafter.

**Open.** At 820 the resulting upper bound at \(b=56\) is 335632, with margin 159. At 821 the margin is five. Increasing to \(b=57\) leaves gaps of 604 and 759 respectively. These are gaps in the sufficient estimates. Neither a counterexample nor an unconditional cutoff at 820 has been established.

**Exploratory.** The shorter exterior side can accommodate only \(2g+m<n\). Replacing twice the one-side estimate by the sum of the long- and short-side bounds gives a numerical maximum of 289 slots at gap 360 for \(n=900\). This computation has not been formalized. It would save only 92 more rows across four contacts, insufficient by itself at 57.

**Verification.** [StrictThresholds](Cutoff820/CoreThreshold/StrictThresholds.lean) extracts both first levels and an actual shortest omitter from admissibility and excess cardinality. It does not assume a pair or triple exists. If a pair does occur and \(r\le3\), only two fixed pairs are needed and \(s\ge59\). At 820 a two-site \(H_3\) with \(r=4,5,6,7,8,9\) requires \(s\ge57,55,52,51,49,48\), respectively. For three sites at \(r=4,5\) the bounds are 52 and 49. The targeted Lean checks used existing compiled dependencies, asynchronous elaboration disabled and warnings treated as errors. The final strict_thresholds axiom report lists only propext, Classical.choice and Quot.sound. A clean project rebuild was not run.

## Separate sides and unrestricted collapse levels

**Proved.** Write \(D(a)=\sum_{j=2}^{a+1}\lfloor a/j\rfloor\). Counting the two directional catalogues separately replaces the divisible contribution \(2D(n-1)\) by \(2D(c-1)+2D(n-c)\). The [integer bounds](Cutoff820/CoreThreshold/SideScalar.lean) give \(100D(a)+29212\le616a\) for \(150\le a<735\), and \(100D(a)+28650\le611a\) for \(150\le a\le682\). [SideSlots](Cutoff820/CoreThreshold/SideSlots.lean) connects this directly to the slot catalogue. For \(150<c\le n-150\) the savings are at least 760 at 821, 740 elsewhere through 833, and 690 from 834 through 885.

For a more peripheral center, omitting it requires at least 50 sites in the four- and five-contact cases. The three progression steps therefore save \(3(\binom{50}2-3)=3666\), enough to replace the interior saving plus the earlier 2829. The [family argument](Cutoff820/CoreThreshold/SharpLeaf.lean) excludes \(b\le 57+\lfloor(n-820)/14\rfloor\) with at most four contacts through 885, and 57 above that. The corresponding five-contact caps are two smaller. At 820 the 604-row deficit at 57 becomes a margin of 136. The corresponding 821 margin is one.

**Proved for arbitrary collapse level.** The [wider divisor count](Cutoff820/CoreThreshold/WideScalar.lean) gives 188 chains per side through 1080. The [late exclusion](Cutoff820/CoreThreshold/Late.lean) combines the three fixed-pair bounds \(n+310,n+374,11n/6\) on successive ranges. For \(H=H_k\) containing \(c\), \(k\ge2\), \(W\in F\) of size at most \(k\), \(H_r\subseteq\{c\}\), and \(B\in F\) omitting \(c\), set
\[
q=(|H|-1)(r-\mathbf1_{c\in H_r})+(|W|-|H|)(k-|H|).
\]
Then \(5670|B|+8269q\le327500\) suffices at all \(n\ge820\). If \(H_3\) has two sites, a counterexample needs \(327500<5670s+8269r\) for \(r<s\), with \(r+1\) replacing \(r\) for direct collapse. Thus \(s\ge23\) always and \(s\ge25\) if \(r<s\). For three sites the analogous bounds are 15 and 17. At \(r=10\), the two-site and three-site minima are 44 and 32. This does not rule out all later collapses.

## Three disjoint ranges of missing intervals

**Proved.** For an interior center, use [three pairs of opposite blocks](Cutoff820/CoreThreshold/Staircase.lean) with widths \((17,150),(23,116),(27,72)\). Each satisfies \(1000(2pn+(t-p)^2)\le69n^2\). If the family exceeds the target, one orientation of each block must be absent. For an interval \([i+1,n-j]\), group its endpoints by \(\max(i,j)\). Swapping the orientation preserves this maximum. This gives disjoint contributions even when different blocks are missing in opposite orientations.

| Range of the maximum | Guaranteed missing pairs |
|---|---:|
| 117 through 150 | \(18\cdot34=612\) |
| 73 through 116 | \(24\cdot44=1056\) |
| 0 through 72 | \(28\cdot73=2044\) |

The three counts total 3712. The fixed-step stock already subtracts three, so the additional saving is 3709. If the common interval point is too close to an endpoint for the rectangles to fit, the smaller ambient endpoint rectangle suffices directly. For a peripheral center and at most four contacts, the exclusion through 57 forces every row of size less than 58 to contain the center. The first two steps save 1650 each and the third saves 1222, totalling 4522.

The [finite-window family theorem](Cutoff820/CoreThreshold/SharpLeaf.lean) combines these with the separate-side bound. Increasing the omitter cap from \(a\) to \(a+1\) costs \(n-a-1\) in the quadratic count. For \(820\le n<886\) the extra 880 covers this cost. At 820 the uniform estimate with \(b=58\) has margin 254 and at 821 the margin is 118.

**Open.** At \(b=59\) the sufficient count still exceeds the target by 507 at 820 and 644 at 821. The inequalities for late collapse exclude a region of parameter space but still allow larger simultaneous omissions. No counterexample has been constructed.

**Uniform extension and verification.** [Uniform](Cutoff820/CoreThreshold/Uniform.lean) uses the 3709 saving in the weighted count above the finite window. Through 900 the four contact pairs cost at most \(4(n+310)\). Starting at 901 the earlier fixed-pair estimate suffices by the quadratic comparison at 901. The exclusion through 58 holds for every \(n\ge820\) with a singleton \(H_3\), and also if \(|H_3|=2\) and \(H_4\) is a singleton. Targeted checks used the existing compiled dependencies with asynchronous elaboration disabled and warnings treated as errors. The final axiom reports for four_contact_uniform, singleton_three_58, shared_three_four and late_thresholds list only propext, Classical.choice and Quot.sound. No clean project rebuild was run.

## All orders from 820 and the independent large-omitter route

**Mathematical audit.** Reviewed the new [all-orders draft](Cutoff820/AllOrders/all820/README.md) against the original Jain and O’Keefe sources and the checked near-star application. The separate .md and archived README match. My assessment is that the ordinary computer-assisted proof covers every n ≥ 820 with the cited lemmas. The [audit](Cutoff820/AllOrders/AUDIT.md) details the ordering of witnesses in ties, prices and exception partitions, the cut contraction and far-core cases, the continuous normalized comparisons and the tail. No inference from a single board is required. The supplied transcript matches local runs with Clang UBSan and GCC 15 signed traps and library assertions. [Verification details](Cutoff820/AllOrders/REPLAY.md)

**Proved in Lean.** The new modules prove a three-pair cover, uniform first-contact and nonunit estimates, exclusion of the dense short-row case with an omitter at most 6% of n, and a simultaneous collapse bound from 5300 for 40s² ≤ 81n with a row of size at most three. Additional checked results cover forbidden multiples of a pitch, the basic missing-edge inequality, the wing minimum, coding of actual and assigned intervals, one contraction, preservation of positive cut width, inversion from the prefix inequalities and the general telescoping estimate. The final targeted runs used warnings as errors. Printed dependencies contain only propext, Classical.choice and Quot.sound.

**Conditional.** The [independent alternative](Cutoff820/LargeOmitter/README.md) weakens several counting inputs at the cost of a new split at pitch three. Its rational inequalities pass under the stated remaining inputs. This route is unnecessary for replay of the new manuscript.

**Failed simplifications.** Removing the cut improvement fails the comparison at 820 with r=s=10. Keeping the nonfar estimate but dropping the far estimate fails at 820 with r=s=17. Width zero would not preserve a strict separation when two adjacent starts are merged. The Lean statement requires positive width, which follows from the actual pitch and block size. None of these failures is a counterexample to the cardinal bound.

**Open formal work.** The main theorem at 820 is not yet a Lean theorem. Outstanding dependencies include the sharp fixed-progression lemma on a retained board, the grid correction and intrinsic prices, the full clique, coverage and deficiency arguments, and a certified bridge between the finite computations and actual families. The previous unconditional Lean cutoff is 1,220,000. No clean rebuild of all dependencies was attempted.


## Fixed progressions and contacts

**Proved in Lean.** The sharp retained-board and union bounds are now proved in [Jain.lean](Cutoff820/AllOrders/Jain.lean), superseding that part of the preceding open list. The strict targeted checks for Layers, Tracks, Selection, Packing, Payments and Jain succeeded. Both final declarations use only propext, Classical.choice and Quot.sound. The proof uses private-site deletion and an injection into a supply bounded by the number of retained sites outside the progression.

**Proved in Lean.** [First contact](Cutoff820/AllOrders/Contacts.lean) bounds a crooked class through x meeting B on a retained board U by |B|(|U|−2)−C(|B|,2). Use B intersected with U when previous sites have been removed. The proof accounts for the empty list and the final two-site board. The same module proves the two-site partition estimate and p+y ≤ 3n−5 for the dense short-row case at n ≥ 4.

**Proved in Lean.** [Shared sites](Cutoff820/AllOrders/Shared.lean) uses finite AP intersection closure. When at least two crooked rows share K of size at least two, the number of rows plus |K| is at most the board size. For a singleton family allow one extra. [Average](Cutoff820/AllOrders/Average.lean) and [HighEdge](Cutoff820/AllOrders/HighEdge.lean) give the degree sum estimate after discarding vertices of original degree at most one. [Degrees](Cutoff820/AllOrders/Degrees.lean) bounds the two missing-vertex classes and the class through both endpoints.

**Disproved strengthening.** For a singleton family on U = K = {1,2,4}, the only row can be U. The common-site bound without the extra one would give 1+3 ≤ 3. This does not affect the fixed-progression lemma because K is crooked.

**Open formal work.** The two-site count still needs the genuine AP stock and the branch comparisons. The general ordering of omitter witnesses, clipped grid corrections, intrinsic prices, clique and pitch bounds, enclosing-pair estimates and certified numerical comparisons remain to be assembled. The computer-assisted argument and the unconditional Lean theorem at 1,220,000 retain their previous status.

## Final-range counting

**Proved in Lean.** [TripleGraph](Cutoff820/AllOrders/TripleGraph.lean) derives the forced-neighbour condition from admissibility and the actual rooted triples. For N exterior sites, T triple edges, p pair labels, y crooked omitters and m missing edges it yields N(p+y) ≤ N(N+1)+4m when p+T>N. [Wings](Cutoff820/AllOrders/Wings.lean) proves 4Q ≤ 2m+N whenever every internal pair of each of two disjoint wings is missing and Q counts missing crossing pairs. [FinalRange](Cutoff820/AllOrders/FinalRange.lean) proves the numerical implication uniformly for N ≥ 819. It suffices to use the weaker 250m ≥ 11N² from 200m ≥ (3N−4)(3N−14).

**Conditional.** To apply this count to the last range of the manuscript one still needs the geometric identification of the wings and enclosures and the price estimate 200|F|+28m ≤ 200D+261N+200(p+y)+28Q. These statements are not consequences of the scalar comparison alone. The other ranges need independent arguments.

**Checked assembly.** [LastBranch](Cutoff820/AllOrders/LastBranch.lean) derives the missing-edge inequality from an omitter W with 3N ≤ 10(N−|W|)+4. Every pair outside W is missing since its rooted triple would miss W. The theorem last_branch combines the resulting inequality with the graph, wing and price bounds to deduce |F| < D. This is conditional on the explicit hypotheses above. The strict Lean checks passed, with only propext, Classical.choice and Quot.sound in both printed dependency lists. No clean rebuild was performed.

## Wing construction and intrinsic prices

**Proved in Lean.** [Geometry](Cutoff820/AllOrders/Geometry.lean) defines the actual triple edges, pair labels, crooked omitters and strictly enclosing exterior pairs. It uses all exterior sites strictly left of some interval omitter and all strictly right of some interval omitter. These enlarged wings are disjoint by pairwise intersection. The rightmost site of an internal left pair witnesses an interval omitter missing both sites, and the leftmost site works on the right. A strict enclosure misses the enclosed omitter at both endpoints. Thus 4Q ≤ 2m+N follows directly from admissibility, even when there are no interval omitters. The last-range theorem no longer requires any wing or enclosure hypotheses.

**Proved in Lean.** [Intrinsic](Cutoff820/AllOrders/Intrinsic.lean) counts triples that cannot lie in any progression inside the row. This definition immediately gives privacy in an admissible family. For row size a and longest progression length k, the consecutive bound is (a−1)(a−k)−(a−2). A triple formed by two consecutive gaps incurs at most one duplicated charge. [TripleStock](Cutoff820/AllOrders/TripleStock.lean) injects a rectangle of size floor((n−1)²/4) into the genuine AP triples. [FamilyPrices](Cutoff820/AllOrders/FamilyPrices.lean) also subtracts all non-AP triples covered by a genuine member.

**Proved in Lean.** [SieveLines](Cutoff820/AllOrders/SieveLines.lean) and [SieveCover](Cutoff820/AllOrders/SieveCover.lean) give the second price (a−k)U(k) with U(k) the nonnegative part of C(k,2) minus the sum of C(ceil(k/p),2) for primes p below k. For each outside site z, choose the largest divisor g of the core pitch d putting z and the core in one residue. A covering AP of pitch e not dividing g forces a prime from lcm(e,g)/g. If e divides g, its core points lie in the g-step component of z. When d=g this contradicts maximality of the core. Otherwise charge the component to a prime of d/g. In both cases the charged class has at most ceil(k/p) sites. One cannot infer that every point in a finer progression is in the coarser residue class. Only the points in the specified residue were used.

**Open.** The intrinsic prices for the few-short-row branch differ from the final-range weighted bound involving missing edges, pitches and deficiencies. Neither the two rank prices nor that weighted bound follows merely from the wing construction. The geometric interval assumptions in the earlier wing-discount entry are now discharged.

**Proved in Lean.** [PricePartitions](Cutoff820/AllOrders/PricePartitions.lean) uses the maximum of the consecutive and sieve bounds and proves a monotone lower price for size at least b and deletion deficit at least i. The cap is the full triple stock. The pair partition has at most n−2 exceptions and the root partition has at most V₀(s). [Branches](Cutoff820/AllOrders/Branches.lean) derives the two partitions from the short-core thresholds in a hypothetical violation with n ≥ 820. Such a violation has at most n−1 rows of size at most three or violates the last-range weighted inequality. This disjunction does not assert that the weighted inequality holds in the intermediate range.

**Proved numerical comparison.** [DenseStock](Cutoff820/AllOrders/DenseStock.lean) combines the sharper logarithmic genuine stock bound with the full first-contact discount. The analytic estimates use log(410) ≤ 13/2 and apply without enumerating orders.

**Proved family exclusion.** [DenseBranch](Cutoff820/AllOrders/DenseBranch.lean) proves that whenever a violation at n ≥ 820 has more than n−1 rows of size at most three, there is a site common to those rows whose every omitter B satisfies 25|B| > 2n and, from 1350, 200|B| > 17n. This supersedes the earlier 6% exclusion. For 820 through 1349 it leaves a narrow gap up to 17(n−1)/200 in the manuscript's small end of the dense branch. Higher ratios and the few-short-row branch still need further arguments. Strict targeted checks succeeded with only propext, Classical.choice and Quot.sound for the final declarations. Existing dependencies were reused.

## Maximal runs and low-deficit rows

**Proved in Lean.** [RunIndex](Cutoff820/AllOrders/RunIndex.lean) uses the actual components of a row at each positive spacing. [RunCover](Cutoff820/AllOrders/RunCover.lean) sends every triple covered by a progression in its owner to a component and a starting position with a coprime middle offset and span. This bounds the count for a run of length u by the totient sum f(u). Only coverage is needed. [Rank](Cutoff820/AllOrders/Rank.lean) proves both the ordinary and weighted rank inequalities. Each successive three-term progression uses a distinct pair of ranks in one half of the ordered row. The middle rank chooses the half. The sum of u−2 is therefore at most floor((a−1)²/4). Each successive edge is unique at its own pitch, so the weighted sum over runs is bounded by the sum over all rank gaps. The ordinary price follows by comparing each summand of f(u) with its counterpart in f(k).

**Proved in Lean.** [LowClique](Cutoff820/AllOrders/LowClique.lean) proves that more than u+1 shared core sites including a pitch edge force the trace to stay in the core. If the intersection has pitch d/q with q ≥ 2, spacing would give at most ceil(|trace|/q) shared sites while at most u trace sites are outside the core. Thus two owners sharing a block of u+2 consecutive terms have disjoint labels. [BlockCount](Cutoff820/AllOrders/BlockCount.lean) supplies a longest core, its actual spacing, and at least b−2u−1 block starts when row size is at least b ≥ 2u+2 and deficit at most u.

**Proved in Lean.** [LowCount](Cutoff820/AllOrders/LowCount.lean) establishes the bound for the number M of crooked rows of size at least b and deficit at most u. For b ≥ 2u+2,

    (b−2u−1) M ≤ (n−u−2) Σ_d max(0,n−(u+1)d),

with positive d up to floor((n−1)/(b−u−1)) and truncated natural subtraction. For each pitch and start the u+2 consecutive sites form a common block. The labels are disjoint outside the block, with at least one per owner. Counting the incidences gives the bound. The same file automatically rounds the fee v and takes the best of both rank prices and the previous two prices. Its full_partition theorem supplies the low-deficit estimates internally when 2j ≤ b. This does not yet give the sharper clique estimates used for the manuscript's numerical margins.

**Proved in Lean.** [Deficiencies](Cutoff820/AllOrders/Deficiencies.lean) proves that every rooted crooked row has at least one deficient exterior pair. For a class C of such rows of size at least four, the charges are private, avoid triple edges and are disjoint from the missing pairs covered by rooted genuine rows. Thus 2|C| plus the latter covered count is at most the missing count plus the number of rows with exactly one deficiency. The bound on this last number still needs the shape classification.

**Proved in Lean.** [RankReduction](Cutoff820/AllOrders/RankReduction.lean) imposes both four-price tests and the original deficiency budget on every violation starting at 820, using only admissibility and the size violation. [PitchPacking](Cutoff820/AllOrders/PitchPacking.lean) separates eligible pairs by their actual gcd and combines this injection with the deficiency budget and the summation over pitches. [PitchSum](Cutoff820/AllOrders/PitchSum.lean) verifies the rounded prefix estimate and nine scalar inequalities at span 1600 and above.

**Conditional.** Applying the pitch bound still needs the per-pitch rectangle estimate, the primitive-pair sieve and the finite pitch certificates. The scalar tail comparison does not supply the underlying sieve. The sharp clique count is still open.

## Single-deficiency bound without the shape classification

**Proved in Lean.** [SingleCore](Cutoff820/AllOrders/SingleCore.lean) and [DoubleStep](Cutoff820/AllOrders/DoubleStep.lean) prove 4β ≤ 3(n−1) for every admissible family and any class of crooked rows through c of size at least four, where β counts rows with just one deficient pair. This supersedes the earlier obligation to classify shapes for this estimate.

Fix a nearest exterior site x of a row, at distance d. The component through c at step d misses exactly one site z. A second nearest site at distance d would give the same deficient pair with z, hence must be x. The row has at least four sites, so its component contains a site at distance 2d on the side of x. The triple formed by this site, c and z is covered by a progression inside the row. Its step divides 2d and is at least d. Step d would absorb z, leaving step 2d. When z lies on the side of x it must be at distance at least 4d. Otherwise the existence of the second site still forces 2d to fit on the arm of x.

Two rows using the same x and direction for z cannot be distinct. The shorter doubled run puts its exceptional site in the other row, contradicting privacy. Thus each arm of length L contributes at most floor(L/4)+floor(L/2). The auxiliary arm estimate needs c ≥ 1 because the left interval on natural numbers would otherwise contain zero. The actual board supplies this condition.

**Checked consequences.** The joint_root theorem gives 2|C|+X ≤ C(n−1,2)+floor(3(n−1)/4), with X counting all exterior pairs covered by rooted genuine rows. The pitch_with_refund theorem inserts the same explicit allowance in the pitch sum. Per-pitch hypotheses remain open. The printed dependencies for these results are propext, Classical.choice and Quot.sound.

**Proved scalar comparison.** [FewScalar](Cutoff820/AllOrders/FewScalar.lean) bounds the expression for the case 2s² ≤ 5n over the whole real interval 27/20 ≤ z ≤ 8/5 by chord inequalities for the reciprocal square and the fourth power. This still requires the combinatorial input to (10.4). Targeted checks used existing dependencies with warnings treated as errors. No clean rebuild was performed.

## December 19, 2026 — repeated cuts, compensation and primitive pairs

**Proved in Lean.** [CutFamily](Cutoff820/AllOrders/CutFamily.lean) gives the repeated-cut inequality for specified split coordinates. [Enclosure](Cutoff820/AllOrders/Enclosure.lean) and [Compensate](Cutoff820/AllOrders/Compensate.lean) give the two adjacent deficiencies when the enclosing interval is present, and a family-wide allowance when it is absent. The budget holds for any subset of the enclosure set.

**Proved in Lean.** The [primitive-pair bound](Cutoff820/AllOrders/PrimitiveBound.lean) holds for arbitrary natural a,b,r with r ≤ b. It uses the finite sieve with lcm recursion, charging each surviving noncoprime pair to its actual gcd. The [tail calculation](Cutoff820/AllOrders/PrimeTail.lean) includes composite rough divisors, needs only the first 250 integers and bounds the rest by telescoping over odd indices. The uniform reserve is at least 0.30(a+b)² − 0.64r(b−r) − 3(a+b) − 4.

**Proved with explicit geometric hypotheses.** [Completion](Cutoff820/AllOrders/Completion.lean) bounds the loss in passing to an incomplete rectangle using an extreme left row. [GridSupply](Cutoff820/AllOrders/GridSupply.lean) uses both extreme rows and line coverage. [SievePitch](Cutoff820/AllOrders/SievePitch.lean) handles every height at least 1600 under the scalar column condition, verified for the nine columns in PitchSum. [SafePacking](Cutoff820/AllOrders/SafePacking.lean) uses the signed catalogue and a pivot common to the interval omitters under consideration to separate usable pairs from positive enclosures. A consecutive pair straddling the pivot cannot strictly enclose an interval omitter, since the AP that produced it would miss that interval.

**Audit and limitations.** Targeted Lean 4.19 checks ran with warnings as errors. The printed dependencies of the new principal theorems contain only propext, Classical.choice and Quot.sound. No new disproof. The lower cutoff remains an open formalization goal. The numerical replays do not prove the finite prefix bounds to Lean. See [audit](Cutoff820/AllOrders/AUDIT.md) and [replay](Cutoff820/AllOrders/REPLAY.md).

**Conditional family theorem checked in Lean.** [FamilyPitch](Cutoff820/AllOrders/FamilyPitch.lean) proves family_excess. Let G count rooted AP members of size at least four and X count covered missing pairs outside positive enclosures. For a common span pivot c+Z, a column with z(n−1) ≤ Z, 0 ≤ z, l ≤ 100 and tailOK, and prefix data p,q,K at scale S, Lean proves S·100G ≤ S·lX + (n−1)K. The prefix hypotheses require the grid comparison through 1599, monotonicity and zero initial value, rounded increment bounds, and the sum of the rounded increments. The arm lengths, coverage, pitch packing, and all heights ≥1600 require no additional counting hypotheses. The check of arms, per_pitch and family_excess reported only propext, Classical.choice and Quot.sound.

## December 19, 2026 — Part 6 continuation from d66ef6a

**Proved.** The strengthened rank_witnesses and the original corollary keep the same thresholds and center. The new discount_budget in Compensate handles every discount through 50. The first pitch column is discharged unconditionally with a checked four-cell count, three pivot bounds for each pair of arm lengths, and an analytic tail starting at height 450. The checked increment total is 117983334. The numerical all820 regression reproduced replay.txt independently of those Lean checks.

**Proved on actual families.** Erdos272.Nonstarred.Cutoff820.AllOrders.high_omitter in [HighOmitter](Cutoff820/AllOrders/HighOmitter.lean) excludes the high-ratio dense branch, including reflection. The proof does not require 400s² ≥ 729n. Its transitive axiom report is propext, Classical.choice and Quot.sound. The data certificate verified uses only propext and Quot.sound. No new disproof.

**Open.** The middle dense comparison, remaining eight pitch columns, parity case, few-short-row and small-omitter arguments and the window theorem require further formalization. No unconditional 820 endpoint has been added.

**Proved.** [DenseChecks](Cutoff820/AllOrders/DenseChecks.lean) and [DenseResidual](Cutoff820/AllOrders/DenseResidual.lean) close the residual low-ratio case. At 841, using 3n−5 in place of 3N reduces the required saving to 42. The full arm rectangle over pitches 13 through 25 already suffices. The fixed-pitch bound applies to every relevant subfamily, and stock841 applies the savings before the contact count. The checked remaining_low theorem forces 17(n−1) < 200s for any counterexample with more than n−1 short rows and the selected witnesses.

### Part 6 parity and clean replay

**Proved locally.** The odd-omitter branch now has the nearest-odd deficiency, payment at that endpoint, weighted refund and primitive-pair packing outside the even-even stock. The lower bound on that stock gives the manuscript's V for all n ≥ 820. The 19 declarations checked by the staged milestone audit used only propext, Classical.choice and Quot.sound.

**Replay failure.** On 7026746 the GitHub all-orders arithmetic job passed. The clean kernel job failed before the endpoint on the old SideScalar and WideScalar kernel reductions. The private names of their tests overlapped with those of StrictScalar. Gave the two sets distinct names and matched the per-module Lean settings to the targeted checks. A fresh local closure of these three scalar modules succeeded. The cause of the remote failure has not been independently isolated.

**Open.** Pricing the remaining pitch columns and deriving both geometrical estimates, stock bounds and box comparisons still require proof. No endpoint acceptance.

**Proved locally.** [PositiveWings](Cutoff820/AllOrders/PositiveWings.lean) and [EnclosureArea](Cutoff820/AllOrders/EnclosureArea.lean) give both missing-edge estimates. For the area estimate the inverse adds s to the larger endpoint of a compressed pair. The two end intervals count disjoint sets of unused pairs. For the wing estimate an edge among the exterior sites forces a positive left endpoint via the interval witnessing the least right site.

**Conditional and specialized results.** [DensePrice](Cutoff820/AllOrders/DensePrice.lean) proves dense_second with an explicit usable-slot price premise. The first certified column gives dense86 directly from the family, dense short rows, a common pivot, the short core and the specified parity choice. It retains the left-arm term and the number of noninterval genuine omitters. No conclusion about the entire middle range follows from this alone.

**Proved for every n ≥ 820.** [DenseGeometry](Cutoff820/AllOrders/DenseGeometry.lean) verifies outside_lower and geometric86. In the band 3N/8 ≤ s ≤ 502N/1000, every genuine noninterval omitter has step two. Start half-indices and excess lengths give an injective pair code because intersection fixes the start parity. Combining spaced_stock, dense86 and positive_wings gives step_two_exclusion. Reflection removes orientation. The new dense_three_eighths restricts every dense counterexample to 17N/200 < s < 3N/8 on the same witnesses. All five declarations printed only propext, Classical.choice and Quot.sound in the targeted Lean check.

**Open.** Next prove Primitive.slots83, with the precise target in the [audit](Cutoff820/AllOrders/AUDIT.md). Both the remaining dense interval and the complementary cases are needed to establish upper_820_window. The independent arithmetic regression is separate from the Lean proof.

## December 19, 2026 — Remaining pitch columns

**Verified.** The clean run for b18a772 passed both arithmetic jobs, the local module closure, milestone checks and old bridge checks, then rejected the missing Main module. The scalar replay obstruction from 7026746 did not recur.

**Proved locally.** Primitive.slots83, slots78, slots75, slots72, slots67, slots65, slots58 and slots50 in [Pitch83](Cutoff820/AllOrders/Pitch83.lean) each printed only propext, Classical.choice and Quot.sound. Heights through 164 use a proved pivot skipping rule. Heights 165 through 449 use the original certified coprime table and a quadratic comparison. A sharper inclusion-exclusion error bound covers 450 through 1599. The earlier tail proof applies thereafter. The numerical staircase totals agree with pitch.cpp.

**Additional proved inputs.** fixed_stock uses intersection to recover the common starting residue at any fixed pitch. two_three_stock bounds the noninterval omitter count when 25s ≥ 7N. length_area converts a length-constrained rectangle to the eightfold area inequality. Applying these estimates to all the necessary families and reaching the endpoint remains open.

## December 19, 2026 — Dense reduction at scale 819

**Verified build.** The pitch-column commit 6c6e9a1481e8bfe88ea30aa4b3d98d4a60d2ec64 passed both arithmetic jobs and the clean module and milestone checks in [run 50592821428](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50592821428). The endpoint check rejected the missing Main module as expected. The overall gate failed.

**Proved locally.** dense_seven_twenty_fifths reduces the dense interval to 17N < 200s and 25s < 7N. first_estimate includes the rooted series and the extra stock after residue competition. second_estimate retains the nonunit stock and the parity and enclosure corrections. dense_middle_obstruction uses both estimates for one oriented tuple. normalize_middle and dense_reference turn this into a necessary condition involving only real parameters at scale 819. The proof sums through step 11 in both parity cases, including all rounding costs. The real area and pivot product estimates in ScaleBoxes justify using the feasible point nearest the midpoint of each interval.

**Disproved intermediate.** The upper endpoint of the length interval cannot bound the isolated squared wing correction. At left distance zero it decreases from 749² to 748² when s increases from 70 to 71. The proof of enclosure_box retains the term −2(819−s)² and bounds the two together. Both first_box and second_box now pass.

**Conditional.** certified_sound checks the implication for any tree built from two closed children, the infeasibility test or either valid scalar test. dense_upper_of_coverage still needs the pair of concrete trees. No branch is closed by the output of a Python program.

**Arithmetic only.** An initial fixed-step experiment used the manuscript's extra unit and found 2,422 and 380 successful boxes. The final [generator](Cutoff820/AllOrders/reference_boxes.py) uses the proved firstExcess, giving 2,414 and 380 respectively, with no discarded regions. The maximum depths are 45 and 15. Details and margins are in [REPLAY](Cutoff820/AllOrders/REPLAY.md).

**Open.** Prove reference_coverage in ReferenceCertificates.lean as specified in [AUDIT](Cutoff820/AllOrders/AUDIT.md). After the dense branch, handle the few-short-row and small-omitter ranges, including the scaled range, then prove upper_820_window and rerun the endpoint audit. The unconditional Lean cutoff remains 1,220,000.

## December 19, 2026 — Dense branch closed

**Proved locally.** Reference.reference_coverage and Reference.dense_upper in [ReferenceCertificates](Cutoff820/AllOrders/ReferenceCertificates.lean). For every n ≥ 820 the upper bound follows from admissibility and strictly more than n−1 short rows. The proof checks both explicit trees in GridData, proves their integer tests imply the required real bounds and instantiates the closed-cut induction. Grid.pass_true and Grid.pass_false depend on no axioms. The two family milestones use only propext, Classical.choice and Quot.sound.

**Open.** With the dense branch removed, every remaining potential violation has at most n−1 short rows. The full n ≥ 820 endpoint remains open.

## December 20, 2026 — Few short rows and the two residual alternatives

**Checked build.** [Run 50597901613](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50597901613) at 5e870f12b0aacf1856f65c0f07770ac12e42bccd passed the dense branch build, its 106 milestone checks and both arithmetic jobs. The endpoint gate failed with Main still absent.

**Proved locally.** [Residual](Cutoff820/AllOrders/Residual.lean) rules out all dense families, the elementary small-omitter cases through r = 6 or with a pair or two short rows, and the large-omitter cases except 2s² > 5n and 77n < 1000s < 300n. This is a necessary condition for a violation at every n ≥ 820. The proof retains the actual size-s omitter and both price tests. [Occupation](Cutoff820/AllOrders/Occupation.lean) counts all interval triples directly. [ExceptionalCount](Cutoff820/AllOrders/ExceptionalCount.lean) proves the omitter shortfall by an injection using a common pivot, pitch, side and the extra site's index modulo five. An initial proof attempt used only longest A ≤ core.card at a point requiring the reverse inequality. The final proof derives it from the core being a nonempty progression in A.

**Conditional and open.** The integer joint_budget now follows from the branch assumptions. It still requires useful simultaneous upper bounds on the nonunit stock and the interval and rooted terms to contradict a violation. The remaining small-omitter proof needs the corrected fixed-pair and line counts and certified arithmetic. The endpoint has not been established.

**Further proved locally.** [MixedSlots](Cutoff820/AllOrders/MixedSlots.lean) injects each uncovered mixed pair into an absent interval slot. [MixedWeight](Cutoff820/AllOrders/MixedWeight.lean) supplies the weighted bound. [JointIntervals](Cutoff820/AllOrders/JointIntervals.lean) combines it with ordinary_off after clipping the displacement to the last feasible start. These estimates use the actual family and a right-facing pivot. The next obligations are the arm-sensitive nonunit stock, both orientations of the normalized comparison and the remaining numerical boxes. The proposed first type is recorded in [AUDIT](Cutoff820/AllOrders/AUDIT.md).

## December 20, 2026

**Proved in Lean.** [NonunitArm](Cutoff820/AllOrders/NonunitArm.lean) proves nonunit_arm including genuine triples. For each occupied step, subtract the missing triangle in the endpoint rectangle around an extreme common site. Only the excess φ needs the cutoff at step 16. [FewCover](Cutoff820/AllOrders/FewCover.lean) verifies the 256 direct and 950 joint comparison leaves. [LargeCase](Cutoff820/AllOrders/LargeCase.lean) proves large_upper for all n ≥ 820 in the closed range 729n ≤ 400s². It uses reflection on the actual family and preserves the minimality of the selected omitter. The local audit through small_only passed 186 declarations with only the three permitted axioms.

**Open.** From small_only it suffices to rule out the strict small-omitter case with 7 ≤ r ≤ s, no pairs and at most one triple. The unrestricted endpoint is still absent. The arithmetic replay alone does not discharge the family bounds or the coverage proofs.

**Proved in Lean.** [SupportOrder](Cutoff820/AllOrders/SupportOrder.lean) and [ContactSeries](Cutoff820/AllOrders/ContactSeries.lean) use the first two choices to obtain the later shortened omitter lists. [FirstWeight](Cutoff820/AllOrders/FirstWeight.lean) derives W₁, including r=s. [SmallWindow](Cutoff820/AllOrders/SmallWindow.lean) rules out all triples at n≥2500 and forces n<16(r−1)² for n≥14400.

**Proved in Lean.** [ClippedPairs](Cutoff820/AllOrders/ClippedPairs.lean) proves that comparable finest steps suffice for the sum of the full deficits to fit within the retained board outside the two anchors. This handles every prime-power gap. The induction chooses the coarsest of the finest steps, so the other rows contain that run. Applying this to an arbitrary row would require an additional argument.

**Proved reduction.** The theorem clipped_obstruction minimizes a failing subfamily on its own union for any fixed clipping level and correction. Each row has fewer private sites than its clipped deficit, and another row misses its finest run. No assumption about the interval structure of the retained board is used.

**Conditional.** [WeightedContacts](Cutoff820/AllOrders/WeightedContacts.lean) propagates a fixed-pair estimate to both contact lists. It uses two copies only for 2g<n, and a free threshold to bound the sum of the largest corrections. The specialization clipped_total still requires a proof of the bridgeCorrection pair inequality.

**Open.** The precise next target bridge_pairs is recorded in [AUDIT](Cutoff820/AllOrders/AUDIT.md#weighted-first-contacts-and-the-next-open-implication). The small direct range needs additional corrections and the remaining ranges need geometric and numerical coverage. No new counterexample or disproof was obtained.

### December 20 continuation on the weighted fixed-pair bound

**Proved in Lean.** [BridgePairs](Cutoff820/AllOrders/BridgePairs.lean) proves bridge_pairs and the all-order, all-column theorem bridge_all. The proof treats arbitrary incomparable steps. It keeps the original rows, reserves their complete internal grids, and assigns distinct labels to missing grids and to eligible exterior extensions. Two residual exterior charges at one site would force the lcm of the two principal steps to be divisible by itself times a prime. The proof handles the unit gap separately within that implication. The source comparison and full argument are in [AUDIT](Cutoff820/AllOrders/AUDIT.md#fixed-pair-correction-for-arbitrary-gaps).

**Proved in Lean.** [BridgeSpan](Cutoff820/AllOrders/BridgeSpan.lean) proves span_pairs with the original span and retained-site count. [BridgeTests](Cutoff820/AllOrders/BridgeTests.lean) proves small_columns from a violation at n≥820. It carries both price updates, including the previous count cap and the actual minimum row. The equality case |K|=r has no first-partition exceptions.

**Arithmetic evidence.** Substituting only the unrestricted correction into the direct program left 50 of 180 single orders unresolved. Using the span correction with N=998 left 820–823 unresolved. Using that span and the minimum-row split passed all 180 single orders in 501,529 intervals. These failed relaxations do not produce counterexamples. The archived programs are unchanged.

**Conditional and open.** The two updates accept any certified lower prices and low-deficit upper bounds. Sharp finite clique and cut estimates, the four-label bound in the scaled range, numerical price certification and the coverage proofs remain. The next target is [scaled_low](Cutoff820/AllOrders/AUDIT.md#next-lean-target). The full endpoint remains open.

**Additional Lean results.** [BridgeStock](Cutoff820/AllOrders/BridgeStock.lean) proves exact_step_stock, ordinary_stock, nonunit_step_stock, gap_stock, nonunit_direct and bridge_nonunit. The per-length argument counts possible indices of a common pivot. The short-row argument counts possible positions of the anchors at each divisor of their gap. The sums remain explicit in Lean.

### December 20 continuation on the scaled proof

**Proved in Lean.** [ScaledWindow](Cutoff820/AllOrders/ScaledWindow.lean) proves exact_cutoff_14400 with just 14400 ≤ n. The previous unconditional cutoff was 1,220,000. The general pitch packing in [ScaledPitch](Cutoff820/AllOrders/ScaledPitch.lean) gives the four-label estimate scaled_low. Taking the pivot over all heavy subfamilies handles cliques surviving deletion.

**Proved in Lean.** One fixed slope, 9/10, suffices throughout. This reduces the scaled comparison to 91 exact rational checks and allows the intrinsic price to vanish for b < 54. A parity estimate, four run values and the quarter sieve give the remaining row prices. Summing a divisor majorant gives 704, 995 and 1334 for the three finite cases. The cubic bound handles any larger number of prime factors. Details and the distinction from the original rectangle proof are in [AUDIT](Cutoff820/AllOrders/AUDIT.md#four-label-packing).

**Finite progress.** The pitch-dependent block width and clique bound now follow from the finer-pitch obstruction. These bounds apply separately to each chosen core. They do not on their own certify the full low-count function in direct.cpp or bridge.cpp.

**Open.** The small-omitter comparisons for 820–14,399 need the sharp geometric estimates, lower-price tables, finite coverage and endpoint replay. No counterexample was found. The two archived arithmetic comparisons remain separate evidence.

**Further proved results.** [FiniteLabels](Cutoff820/AllOrders/FiniteLabels.lean) proves the label limit γ. [FiniteSites](Cutoff820/AllOrders/FiniteSites.lean) proves the f-clique site bound. [FiniteOverlap](Cutoff820/AllOrders/FiniteOverlap.lean) and [FiniteCharges](Cutoff820/AllOrders/FiniteCharges.lean) establish the quadratic and the charge for pairs with disjoint cores. [FiniteAssembly](Cutoff820/AllOrders/FiniteAssembly.lean) supplies these inputs for fixed-pitch selected cores. It requires explicit clique and label budgets, and uses the board-wide label limit. The separate numerical program also uses sharper limits on collections with few residue lines.

**Exterior labels.** [FiniteExterior](Cutoff820/AllOrders/FiniteExterior.lean) proves that a sufficiently long ordinary interval forces the full block and excludes labels. The next ordinary_union_stock target in [AUDIT](Cutoff820/AllOrders/AUDIT.md#next-lean-target) would turn the long-interval count into a bound on available label sites.

## 2026-12-20 — Ordinary stock, cut alternatives and finite price verification

**Proved in Lean.** The bound ordinary_union_stock works on the union itself, including an empty subfamily. The two extremes among starts of a fixed length give the two terms of the minimum. The proof never needs the ordinary subfamily to be nonstarred. The triangular formula and predecessor test certify lower bounds on the union. The residue calculation allows the two ends of the exterior to round separately.

**Proved in Lean.** Every nonfar owner in a clique has a cut label under the block-length condition. The reflected proof uses a left cut. The new far estimate discards at most w(n−rp) intervals and uses one surviving short interval whose existence follows by a triangular count. Owners missing that interval in their cores must hit it with distinct labels. See [the derivation](Cutoff820/AllOrders/AUDIT.md#cut-labels-and-the-boundary-estimate).

**Proved in Lean.** Fees.table_price verifies all seven finite price columns. The analytic tail starts at 200. The kernel checks the smaller sizes. The column update takes actual weight and low-count bounds as premises. The list coverage argument and interval_upper give the conditional upper bound when all entries are certified.

**Inconclusive numerical tests.** Using the exterior bound alone when a far core is possible leaves failed comparisons at n=820, r=s=17 and n=1000, r=20 even with the minimum-size split. Omitting the large-clique alternatives also leaves failed inequalities. These are failures of sufficient estimates. They do not exhibit admissible families or disprove the conjecture.

**Arithmetic evidence.** The modified short-cut comparison passes both ranges with the split at the actual minimum row size. The sanitized run counted 587,579 ordinary-count intervals. The existing full-reference comparison remains separate. Neither transcript is a Lean certificate.

**Proved in Lean.** The single-residue binning argument, common site for heavy core unions, forced external label, and the three simultaneous bounds on selected lines are in [FiniteAssembly](Cutoff820/AllOrders/FiniteAssembly.lean). The retained theorem finite_pitch follows from the parameterized charge theorem. Solving the quadratic uses integer square roots and includes the zero case.

**Proved in Lean.** [FiniteLow](Cutoff820/AllOrders/FiniteLow.lean) proves **finite_low**. In a family of crooked rows of minimum size m outside E, at deficit u with 2u+2≤m, choose a longest core for every eligible row. The result bounds lowCount by the sum of the new pitch charges. The input p bounds the number of ordinary rows of size at least m from below and each proposed union size must pass UnionTest. The cut triangular number check is inside the bound. The proof includes removal through a common site and the separate case of isolating a heavy residue line.

**Open.** The remaining numerical proof needs bounds on the actual stage inputs for the common witnesses, verified correction tables for the contact weights, kernel evaluations of the stock and pitch witnesses, and certificates covering the order groups and all their indices. The next explicit type is in [AUDIT](Cutoff820/AllOrders/AUDIT.md#next-lean-target). There is no accepted 820 endpoint. The unconditional cutoff remains 14,400.

**Verification.** The ten changed Lean modules passed strict staged compilation. The local audit now covers 366 distinct declarations across five groups, with finite_pitch rechecked after refactoring. The only reported dependencies are propext, Classical.choice and Quot.sound or subsets thereof. [REPLAY](Cutoff820/AllOrders/REPLAY.md#local-milestone-audit-on-2026-12-20) records the commands, scope and base revision. All changes are local.

## December 20, 2026 — normalized and integer price intervals

* **Proved.** Lean checks the subdivisions for the initial 983 trees and the replacement 982 trees, including continuous normalized prices and extensions across changes of board range. It proves the staged recurrences, the first-contact estimates, common-pair and rooted exception counts, the stock-difference comparison for a moving length threshold, the two-piece line estimate, and the full-prime-power correction. The key to the correction is to retain the row realizing each internal layer. See [the detailed audit](Cutoff820/AllOrders/AUDIT.md).
* **Conditional.** The integer recurrence succeeds on a real family when the weights, selected low bounds, fee inputs, genuine budget and scalar comparisons have been certified. The old 983 route uses separate normalized caps. Never use its f=0 or affine terminal comparisons as evidence for a replacement record.
* **Disproved as a replay shortcut.** With the same 982 witnesses, suppressing only the full-prime-power deduction failed 2,363 direct and 2,564 wide order visits. Suppressing only the new far allowance failed 447 and 426, respectively. Reverting only the line rounding failed 308 and 251. Suppressing both lower-end stock refinements failed 12,045 and 48,728. These were temporary changes to the arithmetic checker with the original one-unit reserve. They refute reuse of those witnesses with the weakened estimates, and give no counterexamples to the conjecture. An earlier experiment separating the shortest-row cases did pass the older arithmetic comparisons with more records.
* **Proved.** The far alternative and the lower-end cut now hold for actual cliques. The fixed-start proof takes every right cut and charges each late interval separately. This avoids a global choice of far labels. The rectangle and ordinary cut both transfer across the board range with at most a one-unit parity error after clearing denominators. See [FiberDichotomy](Cutoff820/AllOrders/FiberDichotomy.lean) and [FiberCut](Cutoff820/AllOrders/FiberCut.lean).
* **Conditional.** [FiberPacking](Cutoff820/AllOrders/FiberPacking.lean) proves selected_bound from the numerical witnesses. [FiberAssembly](Cutoff820/AllOrders/FiberAssembly.lean) proves certificate_obstruction. A counterexample would force the failure of a certificate on its own tree.
* **Verified externally.** The pitch replay matched all 3,527 selected caps over 298,548 pitches, and the integer replay passed all 279,555 comparisons. A single upper gap ceiling at 998 fails the strongest header at five pairs (n,a), namely (821,21) and (829,19) through (829,22). Splitting at n=840 passed. This is a failure of the shortcut only.
* **Open.** The numerical witnesses and complete integer tables still need kernel proofs. The staged audit covered 506 distinct declarations across the milestone query and the new cut and packing files. The endpoint remains open below 14,400.

## December 20, 2026 — exact gap ceilings and numerical reduction

* **Proved.** For prefix counts of divisors up to separation 32, each gap through 998 is dominated by 720 or by one of 420 and 840. Summation by parts gives the exact gap maximum when 720≤z≤998 and a≤34. [FiberHeaders](Cutoff820/AllOrders/FiberHeaders.lean) verifies every genuine-stock header in the direct tree, covering 3,600 distinct requested order and threshold pairs.
* **Conditional.** [FiberCertificates](Cutoff820/AllOrders/FiberCertificates.lean) proves exact_of_numbers. Its only three mathematical inputs besides n≥820 are DirectRows, WideRows and WideHeaders. No further admissible-family hypotheses are left in those statements. This is a reduction of the conjecture on the requested range.
* **Open.** Prove all three numerical statements. In particular the verified direct headers do not imply DirectRows. Verify each comparison and the tables from which it is computed. The endpoint gate must remain unchanged. See [the remaining statements](Cutoff820/AllOrders/AUDIT.md#remaining-numerical-statements).
* **Audit.** Thirty new Lean modules compiled strictly. Across the staged runs, 531 distinct declarations matched the expanded query list and used only propext, Classical.choice and Quot.sound or subsets thereof. See [REPLAY](Cutoff820/AllOrders/REPLAY.md#final-local-staged-audit). No fresh full closure or unconditional 820 endpoint was checked.

## December 20, 2026 — wide budgets and first-column intervals

* **Proved.** [WideHeaders](Cutoff820/AllOrders/WideHeaders.lean) and [RowAssembly](Cutoff820/AllOrders/RowAssembly.lean) discharge WideHeaders. The plan lookup covers all 289 wide nodes with 211 distinct tuples. The shared threshold-four stock uses the exact quotient split at every order. The saving relative to that stock is monotone by counting the extra lengths separately for each pitch. A positive saving at a run start stays valid to the end of that run.
* **Proved.** [RowOne](Cutoff820/AllOrders/RowOne.lean) and RowAssembly verify seven direct and seven wide intervals with stage zero and last column one. These account for 4,103 order visits. The positivity proof uses the monotonicity of the fee columns for sizes 7 through 162.
* **Conditional.** exact_of_remaining requires DirectRest and WideRest. Together these represent 478 direct and 490 wide intervals. A verified interval does not by itself certify any particular order.
* **Disproved shortcut.** Replacing the true budget everywhere with the rounded header lower bound failed on 4,509 visits with these fixed witnesses. [RowScalar](Cutoff820/AllOrders/RowScalar.lean) proves that a successful check at the lower budget suffices, and the checker retains the exact comparison as a fallback.
* **External regression.** The contact calculation with a reduced divisor list reproduced the seven weights in every one of the 982 price intervals. There are 1,722 distinct requested prices and 1,035 distinct excess sums across these seven-column tables. The pitch witness exporter reproduced 3,527 selected caps over 298,548 pitches.
* **Proved.** [RowCorrection](Cutoff820/AllOrders/RowCorrection.lean) reduces the correction formulas for columns up to seven to 48 divisor indices. The factor-count estimate and the kernel totient test eliminate all other divisors. [RowEval](Cutoff820/AllOrders/RowEval.lean) proves the computation of the two excess sums used by weight_ok.
* **Proved.** [RowPitch](Cutoff820/AllOrders/RowPitch.lean) and [RowCharge](Cutoff820/AllOrders/RowCharge.lean) derive NumericLow from integer checks of the span, clique width, cuts, split charges and the shortage over the whole board range. [RowPackets](Cutoff820/AllOrders/RowPackets.lean) verifies four individual caps from 393 pitch witnesses. The rooted caps are 13,969 and 20,603. The two common caps are 82,778 and 93,548.

## December 20, 2026 — GitHub Actions replay of the full row inputs

* **External checks.** The [all-orders job at 9c347c7](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50693744269/job/156426683116) passed. It included reproduction of the contact sums, selected pitch witnesses, and scalar comparisons.
* **Candidate.** The [full replay at d12cd3c](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50694613287) generated 968 proposed row certificates using 805 distinct active excess sums. RowOne handles the other fourteen. The prepared data use 24 combinations of correction regime and column number. A separate source inventory checked the proposed row indices against both original record lists.
* **Open.** The required Lean types are Batch.directRowsDone of type DirectRows and Batch.wideRowsDone of type WideRows. Successful generation is insufficient. The generated contact tables, per-row proofs, tree membership checks and final theorem all require a successful kernel replay.
* **Proved in the initial replay.** Both GitHub jobs printed approved dependencies for Contact.v909_2_ok and Contact.v1062_2_ok. The first runner shut down after RowCache. It did not confirm RowTwo.
* **Rejected proof attempt.** At d12cd3c the kernel job failed in RowFast.cost_eq and RowFast.add_blocks. The first simplification left two different match expressions and the second rewrite supplied a natural number rather than an equality. The proposed repairs split the two clipping regimes first and use the recursive equation for both partial sums. The full arithmetic job passed independently. None of the failed module's declarations are counted as audited.

## December 20, 2026 — unconditional cutoff at 820

* **Proved.** At [a5e395d](https://github.com/notesbyjoshua/Lean-Proofs/commit/a5e395deda1029a7d20dc0afd38afd649930cf98), [Main](Cutoff820/Main.lean) establishes Erdos272.Nonstarred.exact_cutoff_820 for every n ≥ 820. The accepted proof includes the two corrected lemmas in RowFast and the previously pending RowCache and RowTwo checks. Both generated row theorems and wideHeaders passed. No numerical proposition remains as a hypothesis.
* **Audited.** [Run 50700963354](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50700963354) passed the arithmetic, all-orders, kernel and final gate jobs. The closure has 492 local modules. All 625 expected milestone names were present. A second check of all 1,692 printed dependency reports, including repeated queries, found no dependency beyond propext, Classical.choice and Quot.sound. The [replay record](Cutoff820/AllOrders/REPLAY.md) gives exact output and source generation instructions.
* **Scope.** This closes the requested range uniformly. For the original conjecture over n ≥ 3, any remaining counterexample must have n ≤ 819. No assertion about which individual smaller orders are open follows from this cutoff alone.

## December 20, 2026 — Structural reduction below 820

* **Proved on paper.** For any nonempty finite set of integers, $G=\binom{|S|-1}{2}-a_3-a_4-a_6+a_7$ is nonnegative and vanishes precisely on APs with at most seven terms. It is at least two on nine or more points. The [proof](Below820/Progressions.md) follows maximal runs at doubled steps and bounds the possible chains at the two neighbours of a median.
* **Proved on paper.** A counterexample must contain either two distinct shared eight-term APs in a single member or a covered seven-term AP with at least three of the four maximal proper traces. This strengthens the earlier finite no-covered-seven test to every order and allows pair members. The proof lists a finer set of necessary configurations and identifies when the seven-term progression must itself be a member. In the pair-free common-endpoint branch it forces seven actual members, and an eighth unless the longest supported seven-term step is divisible by six.
* **Disproved.** Full row rank of the constant and pair columns fails already on a thirteen-point board with an empty transversal graph and no covered eight-term AP. The 18-member example with 32 shadow pairs isolates the common-endpoint configuration. It does not disprove the cardinal conjecture.
* **Checks.** The [test script](Below820/check_diagonal.py) passed 1,580 deterministic individual-set checks. The example was checked directly for admissibility and absence of pair transversals. No family search or Lean formalization was used.
* **Open.** Combine the trace restrictions with near-extremal size. In particular the rank obstruction from two progressions with common endpoints needs a counting argument. The long-intersection case still includes a shared nine-term AP or two eight-point intersections whose other two members meet in at most seven points. The unconditional cutoff remains 820.

## December 20, 2026 — Near-extremal size and repeated progressions

* **Proved by written argument with scalar checks.** The [deletion and repetition estimates](Below820/Separation.md) apply to arbitrary subfamilies of a hypothetical cardinal counterexample. They combine first contacts with a count of windows still available after the genuine AP members have used theirs. The omission witnesses come from the original family even if the retained family has a common point.
* **Bounded intersections.** With all intersections of size at most eight, the excess is impossible from 139. With a member of size at most three it is impossible from 57. The forced pair-free common-endpoint configuration with the same intersection cap is excluded from 47. The large-order tail uses the already verified 820 theorem.
* **Necessary without an intersection cap.** For 200 through 819 at least $0.0148n^2$ members must be deleted to bring all intersections down to eight or fewer points. For 700 through 819 at least 4,624 deletions are necessary to make every nine-term progression occur at most 39 times. The latter gives 116 pairwise disjoint groups of 40 rows with a common nine-term progression within each group. A merger count controls how an avoider forces multiplicity on immediate extensions.
* **Verification.** [check_separation.py](Below820/check_separation.py) passed the displayed ranges. Recalculated the divisor corrections, checked the private-triple fee against all larger sizes through 819, and compared the maximization to a separate evaluation over every shortest size at 11 representative orders. No family enumeration or new Lean work was used.
* **Open.** The conditions do not rule out repeated long intersections. The 13-point rank example remains compatible with the counting results because it is far below the extremal size. The unconditional cutoff is still 820. No transfer of multiplicity to a single maximal extension is assumed.

## December 20, 2026 — Extension counts and a written cutoff of 758

* **Written proof with scalar checks.** [LowerCutoff.md](Below820/LowerCutoff.md) covers 758–819. Keep the distinction between $a=r$ and $a<r$ in the short-row comparison. In the former case no shorter rows need restoration. In the latter the contact list has one fewer class. For large omitters use the direct $s\ge39$ hypothesis, finite harmonic sums, the high-degree edge bound in the middle range and two pivot ranges at the upper end. Combining with the verified tail gives a written proof for every $n\ge758$.
* **Verification.** [check_758.py](Below820/check_758.py) and [short_758.cpp](Below820/short_758.cpp) passed 177,653 small-omitter intervals and 368, 6,401 and 425 rational boxes. The price table was read from the existing verified data and matched the independent archived generator. Only numerical inequalities were checked. The new assembly is outside Lean. The formal cutoff remains 820.
* **Proved by written argument.** [Extensions.md](Below820/Extensions.md) uses the least AP hull of each avoider site to skip intermediate extensions. Different components also have to fit disjoint remainders of the requisite minimum size. The intersection of two covered intervals controls crooked members by gluing traces. If the intervals span the board and overlap in at least $n-3$ sites, the target bound holds from 13. The [short checks](Below820/check_extensions.py) passed.
* **Disproved.** Large multiplicity alone need not survive at a maximal shared AP. A nine-term interval can occur 42 times with maximal extensions of multiplicity two. An exterior-site bound with coefficient one for every pair gap also fails, already at gap six.
* **Conditional and open.** The size bound for components uses a high omission threshold outside the repeated AP. The transfer through one end needs an avoider there. Neither is automatic for a general repeated window. A uniform proof from 13 through 757 remains open here. The first small-omitter comparison that stalled when descending was $n=757$, $a=r=20$, $s=21$, with ordinary count lower endpoint 117,977. This is a failure of an upper estimate, with no counterexample family inferred.

## December 20, 2026 — Regular cuts and the endpoint theorem

* **Baseline and inputs.** At `5466c5aa04c16513aa1a90af3013bd88d630db7c` the [handoff audit](Below820/RegularCuts/Audit.md) reproduced all 3,162 Appendix A rectangles, the extension checks and the earlier 758 arithmetic. Verified the hypotheses of the exported 820 theorem, the local few-avoider and fixed-progression results, and O’Keefe v1 Proposition 23.1. Jain’s [§5](https://github.com/samyakj5/erdos-272/blob/3ec1f327f5d213daad737881db9a4abe540c8909/paper/tex/pairs.tex#L304-L324) motivated the restriction of rooted traces by omitter residues. The unrestricted maximum leaves a linear excess.
* **Written theorem with computation.** The [endpoint proof](Below820/RegularCuts/Endpoint.md) excludes every violation from order 13 when deleting a fixed endpoint leaves AP or empty traces. It pairs the packing of rooted traces with the maximum depth of omitting APs on the same line. The small-order checker closed 45,075 shortest-omitter witnesses in two different tie orders. No families were generated. The endpoint proof uses no external numerical result.
* **Repaired and extended.** Genuine APs outside the board cannot be counted by endpoints alone. Eleven intersecting APs on five sites disprove the local bound. A length-by-step count replaces it. The [width table](Below820/RegularCuts/RegularIntervals.md) uses 3,676 scalar rectangles including the new arbitrary-position column. At order 700 the endpoint width is eight, the two-regular-parts width is thirteen, and the arbitrary-position width is eight. Widths above one use the cited interval-omitter proposition.
* **Conditional.** [The cut argument](Below820/RegularCuts/Cuts.md) bounds the ordinary union in terms of the minimum number of cuts, relates this to the largest omission threshold, and gives restrictions on several simultaneous omitter tests.
* **Open.** The balanced example with $n=100,b=49,s=2$ still defeats the separate allowances. No general proof for the remaining configurations in orders 13–757 was obtained. The written cutoff stays at 758 and the Lean cutoff at 820. No new Lean work was undertaken.

## December 20, 2026 — Opposite exterior sites and several residue lines

* **Proved in writing with finite checks.** The [two-site theorem](Below820/RegularCuts/TwoSites.md) gives the upper bound from 13 for any regular interval of length $n-2$. The former sufficient orders were 78 at an end and 104 in the middle. The catalogue argument passed 1,008,678 initial AP witnesses, with an independent domain count and 1,805 scalar checks. The only extra omitter tests were 178 first-level and 35 second-level uses. Rechecked the original statement of O’Keefe v1 Proposition 23.1 on p. 173 for the long-omitter branch and the local statement of the few-avoider theorem.
* **Disproved and repaired.** A trace on the interior of a fixed pair that contains each of its forced gcd grids need not be one grid. The finer trace on a span $6h$ with interior sites $2h,3h,4h$ is the unique exception. Its charge $4h$ is unavailable as a grid minimum. This gives at most $N$ rows with a fixed two-site exterior pattern and nonempty trace on a regular board of size $N$.
* **General counts.** The [shared-line lemma](Below820/RegularCuts/SharedLines.md) reduces the secondary crooked-row allowance to at most $3(b-1)(N-1)/2$ for $b\ge4$. The additional ranges passed 1,583 scalar rectangles. The [defect argument](Below820/RegularCuts/Cuts.md#two-exterior-sites-and-a-simultaneous-bound-for-separated-defects) bounds genuine rows using all forbidden spans on each pitch line and consistent residue choices across pitches.
* **Open.** At $n=100,b=49,s=2$ the revised secondary allowance 3,699 exceeds the available 576. The separated-defect estimate still needs a complementary bound on crooked rows. No unconditional proof for all orders 13–757 follows. The written cutoff stays at 758, the Lean cutoff at 820. No Lean files were changed.

## December 21, 2026 — Counting long crooked rows by their trace intervals

* **Proved in writing.** The [pivot argument](Below820/RegularCuts/Pivot.md) uses arbitrary groups sharing one consecutive edge. The trace unions of sufficiently large groups meet on one residue line and have a common pivot. Outside it, marking one edge per block of $k-1$ edges suffices for all traces of length at least $k$. A separate weighted argument bounds the number of crooked rows of size at least $m$ on a regular bipartition by $(3+1/K)n^2/K$, $K=\lceil m/2\rceil-1$, without a cutoff.
* **Conditional numerical consequences.** On any single regular cut the second largest minimum omitter size in a violation is at most 24 from 13 through 819, and at most six at 13. For 45–819 more than $n^2/32$ crooked rows have size at most 38. With a regular cut after 49 at order 100 at least 233 crooked rows have size at most 26, and at least 435 have size at most 38. For every interval partition on 45–819, more than $n^2/40$ crooked rows have no block carrying an AP trace of size at least 45. An oversized residual row forces separated defects within the large blocks where its trace is crooked.
* **Checks and repair.** [The cut checks](Below820/RegularCuts/pivot_ranges.py) passed 4,887, 8,344 and 9,567 integer rectangles, plus the smaller-order refinements. [The partition checks](Below820/RegularCuts/pivot_many.py) passed 5,668 and 3,073. An attempted even-size shortcut increased the full minimum from $m$ to $m+1$ on the side losing ties. Only the trace minimum increases. Correcting the private-site denominator left the improved test at 29 unresolved, so the stronger range ends at 28. The checks use no family enumeration.
* **Open.** The lower bounds on short crooked rows do not contradict admissibility by themselves. A simultaneous upper bound on those rows and the genuine stock is still needed. Neither the written cutoff of 758 nor the Lean cutoff of 820 changed. No new Lean work.

## December 21, 2026 — Simultaneous bounds for crooked rows and genuine APs

* **Proved in writing.** [Joint.md](Below820/RegularCuts/Joint.md) charges crooked rows using selected central pairs against missing ordinary intervals. For consecutive occurrences use up to $\lfloor4n/25\rfloor$ pairs in the central fifth. For unrestricted occurrences use up to $\lfloor n/12\rfloor$ pairs in the middle third with total divisor width at most $(n+1)/4$. No compression or regular cut is needed. The formula for the number of survivors uses the previous near-star bound. The [small arithmetic check](Below820/RegularCuts/joint_checks.py) passed.
* **Conditional consequences for a violation.** At order 100 at least 44 crooked rows of size at most 38 meet $[48,53]$ at most once. With a regular cut after 49, the corresponding bounds are 233 of size at most 26 and 435 of size at most 38. The earlier cut and partition checks were rerun. From 98, even without a regular cut, there must be more than $n^2/32$ surviving crooked rows of size at most $1+\lceil4\sqrt{2n}\rceil$.
* **Computer-assisted theorem.** [FourSites.md](Below820/RegularCuts/FourSites.md) gives $\binom n2$ as an upper bound on the subfamily meeting any fixed four sites at least twice, for all $n\ge13$. The proof allows a common site. It combines an interval union estimate with private triples, supported labels and matching. [The checker](Below820/RegularCuts/four_sites.cpp) passed 13–127 with undefined-behavior checks enabled. Of 21,503 placements reaching the catalogue, 159 placement and pair cases required individual row lists, each forced onto an interval with at most five exterior sites. The check never lists families. An analytic estimate covers the tail.
* **Pitfalls.** A single exterior charge need not lie on its owner's grid. The gcd refinement applies when multiple owners share the charge. Distinct supported labels may require the same sites, so their multiplicities are retained. The conditional price for testing a crooked row adds one for that owner before removing its private triples.
* **Open.** No argument yet forces all but one row to meet a common four-site set twice or precludes the dispersed survivors of the central-pair test. The written cutoff remains 758 and the Lean cutoff remains 820. No new Lean work.

## December 21, 2026 — Dispersed contacts and overlapping intervals

* **Strengthened computer-assisted result.** The [four-site bound](Below820/RegularCuts/FourSites.md) improved from $\binom n2$ to $\binom n2-1$ from order 13. The rebuilt checker with undefined-behavior checks passed 22,592 catalogue placements and 244 residual cases. Each of those cases still had at most five exterior sites. The ratio and size bounds are outside Lean.
* **Analytic consequence.** In a violation all pairs with at most one miss form a star, possibly empty. Off its centre every pair has at least two avoiders. Their intersection is the AP of all possible third sites completing a transversal, or empty. The number of transversal triples through any other root is at most $5n^2/16+O(n)$. Two neighbours symmetrically flanking a vertex do not by themselves force the midpoint into the hull.
* **Written result with scalar checks.** [Overlap.md](Below820/RegularCuts/Overlap.md) gives the target for every $n\ge13$ with a regular prefix and suffix sharing at least $\lceil3n/4\rceil$ sites. Complete privacy of the opposite tail permits a pivot test with the minimum opposite length. The triple count, spread of overlap labels and number of genuine APs are bounded together. The [check](Below820/RegularCuts/overlap.py) passed 34,040 order and tail choices without generating any rows. This part uses the earlier two-site result, near-star, Jain and the written cutoff above the checked range.
* **Conditional consequences.** At orders 80–757 a violation requires more than $n^2/64$ defective rows for every tested pair of intervals with both tails of size at least three. On a regular bipartition at orders 500–757, more than $n^2/512$ of these rows in the central placement have size at most 64 and hit a prescribed four-site set at most once. For order 700 cut after 350 there are at least 3,528 such rows.
* **Checks and limitations.** The small-star case is retained even when many distinct triples are possible. The ordinary interval loss uses the six forbidden long intervals to avoid double-counting short placements. The size-59 calculation falls short by 18 at order 505. A smaller overlap, including no overlap, and families with many distributed defects remain open. No change to the written cutoff of 758 or the Lean cutoff of 820. No Lean files changed.

## December 21, 2026 — Smaller overlaps and counts across arbitrary cuts

* **Written result with scalar checks.** [SmallerOverlap.md](Below820/RegularCuts/SmallerOverlap.md) lowers the sufficient regular prefix and suffix overlap from $\lceil3n/4\rceil$ to $\lceil2n/3\rceil$ for $n\ge13$. It counts crossing triples together with ordinary intervals and bounds the nonunit stock using label span and forced roots. [The checker](Below820/RegularCuts/smaller_overlap.py) uses 46,004 general order and tail comparisons plus equal-tail ranges from 38.
* **Centred placement.** [HalfOverlap.md](Below820/RegularCuts/HalfOverlap.md) proves the target for $n\ge125$ when the first and last $n-\lfloor n/4\rfloor$ sites are regular. A group of many opposite singletons forces every owner on another residue line to use all those sites. Thus each edge on those lines has at most one owner. Distant singleton contacts in both tails exclude ordinary intervals. If one tail lacks such contacts, one incident edge at a pivot has a smaller allowance. [The checks](Below820/RegularCuts/half_overlap.py) passed 125–757. At 124 the no-internal small-triple estimate exceeds the target by 43, which gives no example of a violation.
* **Necessary conditions for a violation.** [SplitCharge.md](Below820/RegularCuts/SplitCharge.md) shares one charge between both AP traces. [Corners.md](Below820/RegularCuts/Corners.md) strengthens it using unequal weights, a bound for rows on other residue lines and the missing ordinary intervals determined by each trace's penultimate site. Every regular cut requires more than $n^2/500$ crooked rows with at most three contacts on a side, and more than $n^2/100$ with at most four. At an arbitrary cut also include crooked rows with a non-AP trace. These lists can overlap.
* **Checks and limitations.** [The endpoint comparison](Below820/RegularCuts/corners.cpp) passed all 143,226 order and cut choices per threshold with undefined-behavior checks enabled. It uses sizes, endpoints and steps only. Equal weights alone gave insufficient bounds on unbalanced cuts. For a pivot away from the centre only missing intervals covering that pivot can be deducted. The six earlier exclusions are a separate lower bound on the loss. The comparisons inherit the earlier two-site, near-star and written cutoff results.
* **Open.** There is no proof here forcing the required regular overlap or excluding numerous crooked rows with one to three contacts on one side. A singleton trace on its own escapes the two-surviving-sites test. The unconditional written cutoff remains 758 and the Lean cutoff remains 820. No Lean files changed.

## December 21, 2026 — Singleton contacts and dispersed defects

* **Written result with scalar checks.** [LongCore.md](Below820/RegularCuts/LongCore.md) proves the shadow bound when the omitters of one site have pairwise interval intersections and common intersection longer than half the board. A reserved primitive pair on a line must have scaled gap exceeding half the sum of the two attained extents. The capacity calculation checks 1,128 small extent pairs and uses the prime sieve above them. Any violation from 13 has at most $\lceil n/2\rceil$ pair members.
* **Written result with scalar checks.** [Singleton.md](Below820/RegularCuts/Singleton.md) counts all crooked rows with one exterior site and an AP of at least three sites in an arbitrary interval, together with the genuine rows. The second contact inside the interval excludes ordinary endpoint pairs. The calculation pays for overlapping losses at both ends only once. Multiple trace lines force the entire genuine pitch through the exterior label. Steps 2 and 3 couple the residue choices at their multiples.
* **Conditional requirements for a violation.** For every interval at least one crooked row fails the singleton test from order 13, and more than $n^2/400$ fail from 86. With crooked triples present but no point common to them, at least one failure has size at least four from 98, and more than $n^2/400$ do from 102. At order 100 the corresponding bounds are 57 total and 43 of size at least four in the latter case. At 700 they are 4,559 and 16,457.
* **Dispersed positions.** When deletion of one endpoint gives an AP, the deletion is unique for a crooked row of size at least four. After the triple and two-failed-deletions allowances, a positive remainder $s$ forces two groups of $\lceil s/4\rceil$ such rows with every cross pair incompatible at a single site, up to reflection. This follows by taking order statistics of the first and last core points. It does not require a regular cut.
* **Audit and repair.** An attempted extra unit of loss for one exterior site assumed that a full rooted line always has three sites inside the interval. At $N=2d+1$ the line starting at distance $d$ has only two. The extra unit was removed. The corrected [checker](Below820/RegularCuts/singleton.cpp) passed 286,825 order and exterior-size choices with undefined-behavior checks. Positivity at $(19,2),(25,1),(25,2),(37,1),(37,2)$ uses the earlier two-site result. The new comparisons use sizes, pitches and integer bounds only.
* **Open.** This does not yet exclude a large star of crooked triples, many crooked rows for which both endpoint deletions fail, or the two incompatible groups. The unconditional written cutoff is 758 and the Lean cutoff is 820. No Lean changes.
