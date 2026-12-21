# Audit of the all-orders 820 argument

## Verdict and scope

I find the [attached argument](all820/README.md) sufficient for a computer-assisted mathematical proof of the nonstarred equality for every integer $n\ge820$, using the cited results. I found no uncovered branch. The separate Markdown upload is byte-identical to the archived README. The [complete Lean verification](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50700963354) passed at a5e395d. It uses the later integer-price refinement and proves the reductions on actual families. Earlier development notes below describe intermediate obligations. The final result is recorded under [Verified complete row catalogue](#verified-complete-row-catalogue).

The result concerns families of distinct nonempty subsets of the integer board, with nonempty AP intersections between distinct rows and no point common to all rows. The lower bound follows by taking every pair and triple containing a fixed point, and its complement. Two short rows intersect in at most two points, and each meets the complement in one or two. No point belongs to every row. The size is $N+\binom N2+1=\binom n2+1$ for $N=n-1$. See [lowerBound](../../Basic.lean).

## Sources checked

* [Jain, fixed-progression lemma at cd0016d](https://github.com/samyakj5/erdos-272/blob/cd0016da42eb77faf23d53c9d095d169919e4c42/paper/tex/pairs.tex#L32-L115). Its ambient set is the union of the crooked rows. No interval condition on retained sites occurs. This is the key difference from a bound depending on the span.
* [O’Keefe v1](https://zenodo.org/records/25211062/files/Erdos272-v1.pdf), MD5 `517e0d14bc32f934421a828f883beb53`. I compared the reductions to the original PDF, especially pp. 4, 8–11, 17–20, 33–34, 38–45, 48–50 and 160–163. Only the intermediate estimates are needed. The unrestricted extremal conclusion has an extra linear allowance and cannot be substituted for the desired bound.
* [Near-star application](../LargeExclusiveSplit.lean) and [core thresholds](../DivisorBudget/Core.lean). The former applies to every omitter of the chosen point, including the boundary $10(n-s)=3n+2$. The two largest pointwise minima can coincide. The proof below allows ties.

## Small omitters

Use the strict condition $400s^2<729n$. Thus the last allowed integer is exactly the one used in the programs. The fixed-pair charge has two forbidden anchors plus all previously deleted sites. At the first hit indexed by j this gives $n-2-i-j$, with no change to arithmetic coordinates. In Jain's proof, one must include the index 1 among possible exterior extension indices b. The first exterior sites at distinct b on one side are distinct because their distances are inversely proportional to b. In a common group the intersection reaches the nearer choice, forcing gcd equal to b. The quotients therefore have disjoint prime supports. For the internal payment, the five potentially positive residuals at 2, 3, 6, 10 and 12 use the available parent allowances at 1, 2, 3, 5 and 6 as described there. This gives the full union estimate, including after earlier contacts have been excluded.

A pair row covers the family by its two endpoints. Without a pair and with at least two triples when $r\ge4$, all triples share the required two points. A crooked row avoiding those two contains both remaining labels from two distinct triples. The other elementary branch with $r\le3$ uses the ordered minimum row. Its first site can be chosen maximal by support inclusion among the sites of that row. Every different support omits its site somewhere the first occurs. A tie needs a row missing the tied sites, which exists since $H_r$ has at most one point. That row meets the minimum row at a site of different support, placed second. This proves the shortened witness lists even at $r=s$.

With at most one triple and no pair, remove the triple only from the rows counted. The minimum row and all contact witnesses can still be taken from the original family. If the board is enlarged, each new site has omission minimum equal to the smallest row size. This is at most r. The two largest minima are unchanged. The largest board in a group therefore suffices at the smallest target. At most one deleted row is restored. The code actually aims for one unit below the binomial coefficient before restoration.

### Deletion and triple charges

For a class through a prescribed pair, marking just that pair makes the deletion price in O’Keefe 4.4 at least the unconstrained price. Earlier forbidden sites are absent, so the leading union allowance decreases even though the gap and board span used for corrections stay unchanged. In the ideal recursion of direct.cpp all immediate parents are already decided. A minimal missing composite with two prime factors divides the lcm of its proper divisors. Counting a larger collection of ideals can only increase the upper bound. For the other finite range the simpler positive-part estimate (4.7) suffices. At one site there is at most one contact of each gap exceeding half the board span. Both programs use the correct multiplicity when bounding the sum of the largest corrections.

For a longest progression of length k, the rank and sieve prices in prices.py agree with the inequalities on p. 20. The weighted run inequality charges an edge only at its own spacing, and each such edge belongs to one maximal run. Rounding the needed coefficient up and the resulting count of good triples down is safe. The first $a-j-1$ entries starting at k=2 end at $a-j$. The descending minimum includes all larger sizes. For sizes at least 256 the bound is capped at five units, including for the last two columns. Nonarithmetic triples covered by ordinary intervals are unavailable for any intrinsic charge by AP closure.

For each nonexceptional row the shortfall from price $a_j$ is bounded by the sum of the increments $a_{i+1}-a_i$ for indices $1\le i<j$ with deletion distance at most i. With unit increments this is the clipped deletion shortfall. Exceptional rows pay one clipped unit and may pay zero intrinsic triples. This explains both recurrences, including the cap by an already established bound on the total crooked count. In the second partition every nonrooted row has size at least s, and the number of rooted exceptions is bounded by the first-contact estimate. The length estimate used for ordinary rows shorter than s follows by summing the per-length maxima, which a single middle pivot attains simultaneously.

### Cut compression and far cores

The following details justify the part of the replay most sensitive to undercounting. Use inclusive integer endpoints. Each interval contains the pivot. For a right cut x, intervals ending below x have start at most R, and those ending at or above x have start greater than $R-w$. Merge x into its left neighbor. Only intervals ending at the two merged coordinates can collide, and only starts in the w-site overlap can collide. Each duplicated start loses at most one interval. Reflect for a left cut.

For any subset of the cut sites the map after merging them toward the pivot is nondecreasing with successive differences zero or one. For a pending right cut its two end classes remain separate, since its own boundary has not been contracted. Starting positions on the two sides still satisfy the inequalities with witness the image of R. Indeed if $b+w>R$, then $f(R)-f(b)\le\max(0,R-b)<w$ for positive w. The same holds on reflection. This proves the bound for every prefix of the contractions, even when some right and left cuts are adjacent to the pivot. For exterior coordinates, the same contraction loses no occupied endpoints on the exterior side.

After i merges the number remaining is at most the balanced endpoint rectangle on $n-i$ sites. Thus $4P'\le(n+1-i)^2+4wi$ for **every** prefix. If $A=P'-w(n+1-w)>0$ and $2w<n+1$, the prefix $i=n+1-2w$ is impossible. For the final prefix j, $n+1-2w-j\ge\lceil\sqrt{4A}\rceil$, giving the precise minus one inside the integer square root in cut(). A single inequality at the final prefix would be insufficient.

For a nonfar core whose right extreme is R, if a start exceeds $R-w$, the common pivot exceeds $R-w\ge A_{\rm left}+w$. An interval starting at the union's left boundary covers at least t terms of the core and hence cannot contain any label belonging to that row. All interior labels of the row are consequently to the right of the pivot. Take the least such label x. Every interval ending below x must hit the core, while those reaching x contain the label and must start after $R-w$. This supplies the cut just used. If there is no interior label choose an exterior one. The reflected argument covers the other orientation. The common block ensures chosen labels of distinct owners are distinct.

Far cores in a clique cannot occur on opposite sides, since they share a block spanning w and the interval union spans at least w. Reflect them to the left. The shorter board begins at $r'=(k-t)d+1$ in zero-based coordinates. The possible end count follows by inverting the endpoint rectangle on that board. Removing the first w start columns loses at most $wB'$ intervals. All remaining intervals miss every far core. The cut bound on the shorter board is computed using the **original** forced count on that board, before removing columns. The contraction loss for a subfamily is no greater. Cuts below the shorter board cost no surviving coordinates there.

For positive Q, fewer than Q intervals have length strictly greater than the compressed length minus j, since there are at most $j(j+1)/2<Q$. The chosen surviving interval therefore has length at most the compressed length minus j. Lift it to an original interval. Each far owner meets it in a distinct label, none deleted because all deleted labels belonged to nonfar owners. The contraction is injective on surviving sites. Each nonfar owner accounts for one deleted coordinate, including coordinates below the shorter board when they occur. This proves the allowance $n-j$. The program uses the larger of the two alternatives. Dropping the cut improvement entirely makes the singleton-board tests fail at $(820,10,10)$ and at $n=1000,r=9$. Dropping just the far-core improvement fails at $(820,17,17)$ and at $n=1000,r=20$. These are failures of weaker estimates.

### Summing and scaling

The clique calculation uses the first kind of clique only, so there are no discarded edge-clique exceptions. The shortened cores have length at least $k-t+1$. On each line the greedy marks are that far apart. The same disjoint shortened cores for a fixed label justify gamma. For cliques of size at most a, each site lies on at most $fa$ cores. The two incidence bounds and the shared-label term give the D in the source code. In the quadratic comparison the larger root must be rounded down, allowing w separately for smaller families. For a large clique every outside line needs an external label, so the single-line term plus the remaining lines with one label spent is valid. Since $v\le T$, the branch $Z>z$ never tightens the calculation.

The gap recursion for the unbounded tail preserves prime order and only decreases totients. For a term to be positive its totient must be below $10t$. For eleven or more distinct primes the cubic numerator bound divided by the primorial decreases. The normalized estimates then agree with O’Keefe §10.5, with the explicit restoration allowance. The extremal rational value in the transcript lies strictly below $1/2-5/(4\cdot14400)$. No finite search over n is being extrapolated.

## Large omitters

At equality in $400s^2=729n$ the large branch applies. Removing rooted pairs and triples in the few-row branch does not remove any omitter. The intrinsic-triple and coverage estimates only need the pairwise AP property and the specified omitter. At ordinary pivot displacement w, the mixed pairs left uncovered by rooted intervals each force a distinct absent endpoint slot. The extreme intervals cover all same-side pairs. Combining with the private-deficiency estimate at weight $(1-w)^2/2$ gives the joint maximum in the draft. If the pivot points toward the shorter arm, enlarging that arm to the longer length only increases the omitter allowance. The maximizer of the relaxed quadratic lies in [0,1]. Hence the derivative in v is nonnegative and the derivative in sigma is nonpositive. For the ordinary and nonunit terms the partial derivative of Phi in its first argument is at most half that argument. This justifies the independent endpoint choices. The factors multiplying the joint bound and the upper bound on alpha are nonnegative. The short sigma range uses the complete series, avoiding an unjustified truncation.

For many short rows the cycle argument is valid. The [Lean cover](../LargeOmitter/Cover.lean) needs only an edge with two nonleaf ends. For large s, if deleting vertices of degree at most one loses a vertices it loses at most a edges, preserving the edge-to-vertex lower bound. Averaging the endpoint degree sum over remaining edges gives the required edge. The common progression for two or more omitters with prescribed neighbors follows by intersecting their AP traces on one chosen omitter. Singleton classes are covered by the weaker allowance in the draft.

In the intermediate comparison, odd pitch-two omitters force rooted pitches to be odd. For the reduced even-even charge, a nearest odd site has an incident deficiency, since otherwise the hulls with the root force the entire row onto its grid and fill both extremes. If all such deficiencies are enclosed, an AP trace would yield an adjacent deficiency outside the enclosure at the odd endpoint. A non-AP trace instead supplies a distinct absent interval. This gives exactly the extra discount in §11.2. Enclosing pairs are missing edges. The two-wing bound uses the union of edges and enclosures, avoiding a double subtraction. The extra ordinary allowance is at most $1+N-L$. Subtracting the nonstarred target leaves the term $-L$.

After normalization the coefficient of $1/N$ in the second comparison, apart from the already monotone E and V terms, is $3-L/N+K_1+3\theta/4>0$. In the first comparison combine the negative target term with the positive rounding terms before increasing $1/N$. The balanced-arm projection bounds each feasible rectangle even in a partially infeasible box by first enlarging its second arm. The sum of all negative slopes in X has magnitude at most 129/200. These facts validate a continuous box check at reference scale 819. In the last range the coefficient on m is negative throughout. The lower bound on $m/N^2$ increases with N while the positive error decreases. This covers all larger N. The exceptional stock calculation at 841 includes the possible one-sided root and saves 609 against the required 44.

## Fixed-progression proof in Lean

[Jain.lean](Jain.lean) proves the retained-board and union versions. A site unsupported by any progression inside its row through the fixed progression is private by the intersection hypothesis. Strong induction removes that row and site together. For supported rows [Selection](Selection.lean) chooses either incomparable runs or an exterior obstruction. [Payments](Payments.lean) separates their charges. [Layers](Layers.lean) and [Packing](Packing.lean) bound the charge supply using actual sites of the board. The small layers of sizes 3 and 6 use the switched label to avoid overcharging. This proof does not assume consecutive retained sites.

## Counting results and last range in Lean

[Contacts](Contacts.lean) proves the retained-board contact estimate, including the empty-list case, and the two-site partition. It uses the actual AP coordinates throughout. [Shared](Shared.lean) supplies an AP containing the shared sites in a family with at least two rows. The singleton exception in the common-site count is necessary.

[HighEdge](HighEdge.lean) removes low-degree vertices, accounts for lost edges and applies [Cauchy–Schwarz](Average.lean) on the remaining graph. [TripleGraph](TripleGraph.lean) turns actual rooted triples into forced neighbours of missing vertices. Combining with [Degrees](Degrees.lean) gives N(p+y) ≤ N(N+1)+4m under the dense short-row condition. [Wings](Wings.lean) proves 4Q ≤ 2m+N from the internal and crossing pair hypotheses. [FinalRange](FinalRange.lean) checks the last sign comparison for all N ≥ 819 using integer arithmetic. The [combined theorem](LastBranch.lean) proves the missing-edge lower bound from the omitter and applies the comparison. [Geometry](Geometry.lean) proves the wing hypotheses and removes them from the combined theorem. The weighted price inequality remains an input.

## Intrinsic prices

[Intrinsic](Intrinsic.lean) and [SieveCover](SieveCover.lean) establish the first two row prices in prices.py. [FamilyPrices](FamilyPrices.lean) bounds their total by the non-AP triple supply less the actual number of distinct non-AP triples covered by genuine members. [PricePartitions](PricePartitions.lean) takes a uniform lower price over row sizes and longest progression lengths, capped by the full triple supply. [Branches](Branches.lean) derives both partitions from the first two short-core thresholds. [Rank](Rank.lean) proves both rank estimates via maximal components. [LowCount](LowCount.lean) supplies the rounded fee, the combined four-price bound and a direct count for small deletion deficit. [RankReduction](RankReduction.lean) applies the new tests to both partitions. The direct count uses shared blocks of u+2 terms. It has no dependence on the number of ordinary intervals and does not yet provide the sharper numerical estimates from §22.5.

## Evidence and outstanding formal work

See [replay instructions](REPLAY.md). The machine computations concern inequalities, not an enumeration of families. There is no assumption of a solved unrestricted problem. The formal gap includes the clipped grid and the explicit occupied-triple estimate, the full clique and pitch estimates on families, and certified arithmetic for the entire branch tree. These are requirements for a Lean proof, distinct from accepting the cited mathematical lemmas in the computer-assisted argument.

## Dense branch update

[DenseBranch](DenseBranch.lean) proves the exclusion with more than n−1 short rows for 25s ≤ 2n at every n ≥ 820 and for 200s ≤ 17n from n ≥ 1350. This uses [DenseStock](DenseStock.lean), the first-contact count and the sharp three-pair cover estimate. The smaller orders still require the end of the manuscript's small-ratio comparison when 2n/25 < s ≤ 17(n−1)/200.

## Pitch and deficiency estimates

[PitchPacking](PitchPacking.lean) separates charged exterior pairs by the gcd of their distances to the center. A non-AP triple covered by a genuine member cannot itself be a family member. [PitchSum](PitchSum.lean) proves the prefix summation step and verifies the nine scalar tail comparisons. The hypotheses still include the bound on eligible primitive pairs and the rounded finite prefix certificate.

[SingleCore](SingleCore.lean) uses a nearest exterior site x at distance d. Any progression containing x and the center inside the row must have step d. Every site outside the component at this step therefore produces a deficiency with x. For a crooked row with exactly one deficiency there is precisely one such exterior exception.

[Doubled spacing and single-deficiency count](DoubleStep.lean) gives a direct alternative to the shape enumeration in the single-deficiency estimate. The nearest site and the direction of the lone exception determine the row by privacy. The arm count supplies the stated refund. The enclosure compensation and pitch calculation are updated below.

## Repeated cuts, enclosures and the primitive-pair sieve

[CutFamily](CutFamily.lean) proves the grid bound for prescribed sets of split coordinates on both axes. Taking subsets of arbitrary combined cardinality supplies every prefix required by the inverse bound. The identification of the required splits in a particular family remains a separate step.

[Enclosure](Enclosure.lean) and [Compensate](Compensate.lean) prove the two-deficiency compensation and its summed budget for any subset Q of enclosures. If an enclosing interval is present, its progression trace with the deficient row gives two adjacent deficient pairs outside Q. If the interval is absent, privacy makes the assignment unique. The budget includes twice the number of absent enclosures and the single-deficiency refund.

[Primitive](Primitive.lean) counts pairs surviving arbitrary finite lists of divisibility tests by inclusion-exclusion with least common multiples. [PrimeTail](PrimeTail.lean) charges surviving noncoprime pairs to their gcd. It checks all integers through 250 free of the six small prime divisors, rounding each reciprocal square up in units of 1/10000000. The finite sum costs at most 0.016. For k ≥ 125 the next odd reciprocal square is at most 1/(4k) − 1/(4(k+1)). This gives a uniform bound of 0.018, including composite divisors.

[Crossing](Crossing.lean) gives the upper bound 16r(b−r)/25 + 7b/5 on coprime crossings. [Rectangle](Rectangle.lean) gives the lower bound 3ab/5 − 3(a+b)/4 on a coprime rectangle. [PrimitiveBound](PrimitiveBound.lean) combines three rectangles, allows both diagonal losses, removes up to three AP triples and subtracts every crossing. With h = a+b the resulting reserve is at least

    0.30h² − 0.64r(b−r) − 3h − 4.

[PitchGrid](PitchGrid.lean) and [Completion](Completion.lean) prove the sharper count with the adjacent boundary pair retained. Each missing mixed pair is its own absent slot. [GridSupply](GridSupply.lean) embeds the left, right and mixed pairs disjointly into the signed catalogue. [SievePitch](SievePitch.lean) combines this count with the analytic comparison for h ≥ 1600. [SafePacking](SafePacking.lean) proves the injection outside positive enclosures through a common pivot. In the boundary case, an ordinary omitter strictly between consecutive sites cannot meet the progression that realizes the pair.

[FamilyPitch](FamilyPitch.lean) proves the passage from the finite prefix hypotheses to the family inequality. For each nonempty pitch it derives 3 ≤ a+b ≤ (n−1)/d and the pivot restriction on the right arm. Pitch n has zero excess. The sum therefore uses n−1 even though the existing global catalogue includes pitch n.

The finite prefix comparison in pitch.cpp and its weighted sum still require Lean certificates. The two arithmetic replays above do not provide those certificates.

## Part 6 — first discount column and the high-omitter branch

[RankReduction](RankReduction.lean) now exports rank_witnesses. It retains the first-collapse statement for every j below r alongside the same center, omitter and price tests. Dropping that field recovers rank_reduction. [Compensate](Compensate.lean) proves discount_budget for every integer discount t from 0 through 50. In the absence of an assigned missing interval, a single-deficiency row needs one charge at 100−t and one refund at t. A nonsingle row needs two charges at 100−t. An assigned missing interval pays 100. The proof sums these alternatives before using the single-deficiency cap.

[SlotCounts](SlotCounts.lean) and [FirstColumn](FirstColumn.lean) verify the finite first-column comparison by a different partition from pitch.cpp. The [generated table](PitchData.lean) stores a 450 by 450 array in base 131072. Its generator is untrusted. The kernel checks both zero axes, diagonal copies and every four-cell gcd recurrence. The table theorem identifies every entry with the actual cardinality of the coprime rectangle.

Write k = 100(a+1), r = w−1 with natural subtraction, and B = 86 times the pair count after AP exclusions plus the proposed price. For w ≤ 1 use the exact zero-pivot slots. At w = 2 the slot (0,2) is excluded and at most b−2 crossing pairs are lost. For w ≥ 3 the upper comparison uses

    (k + 86r)(b − r) ≤ (k + 172)(b − 2) + floor(max(0,86b − 344 − k)²/344).

This follows by completing the square in r−2. Keeping the boundary pair saves 86 on the right of the comparison with B. All pivot positions are therefore covered by three integer tests per arm pair. The jumps are at heights 3, 4, 6, 8, 10, 12, 20 and 32. The proof uses a certified upper envelope, so it does not require a theorem of pointwise minimality of the prefix prices.

Theorem Primitive.First.family86 in [HighOmitter](HighOmitter.lean) has no prefix hypotheses. At height at least 450, completing the square bounds the slot contribution plus the weighted crossing term by 25(h+2)² in hundredths. The sieve pays this and the linear and constant losses since 4h² ≥ 1790h + 2220. For the finite part, step86 proves the increment inequalities and total86 telescopes the ceiling charges. Their total at 1599 is 117983334, within 120000000.

Theorem high_omitter proves the strict exclusion for n ≥ 820 with more than n−1 short rows, a center in the short core at s−1, a size-s omitter, s + floor((3n+2)/10) < n and 1000s > 502(n−1). This proof uses the maximum of the row minima as the pivot and reflects when necessary. Every genuine omitter in this branch is an interval. The interval budget counts actual intervals and absent enclosures against the same positive Q used in family86 and discount_budget. Enlarging Q to all enclosures is done only on the right of the final price comparison. There is no residual price premise.

## Residual dense comparison

[DenseChecks](DenseChecks.lean) checks the stock sum at the largest allowed size floor(17(n−1)/200) for every 820 ≤ n < 1350. The pair and crooked-omitter allowance 3n−5 from many_short_sharp is two less than 3N. Consequently the exceptional stock comparison at 841 needs a saving of 42. The checker verifies a saving of at least 42 for every center using only pitches 13 to 25 and the full rooted rectangle, without subtracting the slots for very short progressions.

[DenseResidual](DenseResidual.lean) proves that each genuine row at those pitches has at most 65 terms. In the residual range 2n < 25s these rows contain the selected center. Encoding by the two arm lengths bounds their count at each pitch by the product of one plus each arm limit. Applying genuine_ap_stock_bound_with_savings then justifies the subtraction on the actual family. The contact budget increases up to the tested size. The existing dense_small covers the remaining orders and smaller ratios.

## Parity for the intermediate dense range

Let M be the missing pairs outside the positive enclosure set Q. Let E be the even-even pairs in M, with distances measured from c. Write X′ for the number of covered pairs outside Q ∪ E and H for the absent enclosures. Assume W belongs to F and every site of W is at odd distance from c.

[OddContact](OddContact.lean) proves that every even-even pair is missing. A rooted crooked row must meet W. Take its nearest site at odd distance. A good pair through this site must use odd pitch, and its first step already has odd distance at least the chosen minimum. This forces the first step to reach the chosen site. The proof of odd_incident uses this to find an incident deficiency. If this deficiency is enclosed and its interval is present, odd_payment produces a deficiency outside Q at the same odd endpoint. If the interval is absent the row can charge H.

[OddBudget](OddBudget.lean) proves for each integer t from 0 through 50

    100 C + (100−t) X′ + (100−2t) |E| ≤ (100−t) |M| + t floor(3N/4) + 100 |H|.

Here C counts the selected rooted crooked rows of size at least four. The proof uses the two disjointness bounds separately for Q and Q ∪ E. Primitive.odd_packing shows that the usable primitive slots still fit in X′. Otherwise their gcd would force even pitch, making their progression disjoint from W.

[EvenStock](EvenStock.lean) proves 16 |E| + B² + 16N ≥ 2N² when n ≥ 820 and c is on the board. It counts the even sites on each side and bounds the removed even-even enclosures by a product of two disjoint positive wing sizes.

## Two bounds on the loss from positive enclosures

Write B = n−c, L = c−1, N = n−1 and S = N−s. In this section m′ counts missing pairs outside positiveQ. [EnclosureArea](EnclosureArea.lean) shortens each enclosing pair (x,y) to (x,y−s). This is still a pair since the enclosed interval has at least s points. Recover the original pair by increasing its maximum by s. On the compressed board from c+1 to n−s the pairs entirely in either of the disjoint end intervals [c+1,c+Z−s] and [c+Z+1,n−s] are unused. This gives

    2 |Q| + (Z−s)₊² + (B−Z−s)₊² ≤ (B−s)₊².

[PositiveWings](PositiveWings.lean) counts missing pairs from the omitter itself, giving S² ≤ 2m + N. If Q is nonempty, all L negative sites are in the left wing. Let a and b count the positive left and right sites in the wings. Among pairs in their union with the negative sites, a triple edge must use a positive left site and a right site. Indeed take the least right endpoint of the pair. Its witnessing interval omitter forces the other endpoint to be positive, smaller and outside the right wing. Enclosures in Q are also in this same product. This gives

    max(S²,(L+a+b)²) ≤ 2m′ + N + 2ab.

Comparing a+b with (S−L)₊ and using 4ab ≤ (a+b)² gives 2S² ≤ 4m′ + 2N + (S−L)₊². When Q is empty the bound follows directly from the omitter. Both estimates use the same Q as the usable slot count.

## Dense family estimate

[FamilyPitch](FamilyPitch.lean) proves slot_excess before replacing usable slots by covered pairs. [HighOmitter](HighOmitter.lean) supplies slots86 with no certificate premise. This allows the same numerical comparison to be used for the ordinary and odd-omitter packings.

In [DensePrice](DensePrice.lean), Z₀ is the actual number of noninterval arithmetic progression omitters, counted by spacedOff. E may be empty. Taking E to be the missing even-even pairs outside Q requires an odd omitter. With t the discount in hundredths and K the pitch allowance in hundredths, dense_second gives

    100|F| + 100L + t m′ + (100−2t)|E|
        ≤ 100D + 100 Z₀ + 100(3n−5) + KN + t floor(3N/4).

The only pitch input is the bound by (100−t) times the usable slot count plus KN. Theorem dense86 supplies it at t = 14, K = 120. The other columns remain to be certified. The missing-edge and enclosure estimates alone do not control Z₀ for general s.

## Step-two exclusion down to 3/8

[DenseGeometry](DenseGeometry.lean) combines the two corrections in outside_lower and proves geometric86 with the optional even-even saving. A separate route from dense86 and positive_wings excludes 3N/8 ≤ s ≤ 502N/1000 even without the extra parity saving.

For any noninterval progression omitting c, let a be its start and k its length. Since k ≥ s, a step of at least three would exceed the board. Hence the step is two. Encode each row by the pair

    i = floor((a−1)/2),    j = i + (k−s) + 1.

Both indices are strictly below floor((N+6−2s)₊/2). Equal codes have the same k. The two rows meet, so the starts have the same parity and their equal half-indices determine the same a. This proves 8 Z₀ ≤ (N+6−2s)₊². The argument works for the empty stock as well.

The wing estimate implies (N−s)² ≤ 4m′ + 2N. Multiplying dense86 by four and discarding the left-arm saving, a family reaching D would require

    14(N−s)² ≤ 400 Z₀ + 1750 N.

For N ≥ 819 the reverse strict inequality follows by expanding the squares. The change in 14(N−s)² − 50(N+6−2s)² − 1750N from s = 3N/8 equals

    (8s−3N)(818N−1488s+9600)/64 ≥ 0.

The starting value is 75N²/32 − 1900N − 1800 > 0. Replacing the positive part by the full square on the cost side is safe. Theorem step_two_exclusion reflects the entire family if necessary. Theorem dense_three_eighths uses this with dense_window and keeps all the original threshold and price fields.

## First additional pitch obligation, now discharged

The first target was proved in Pitch83.lean in this directory, in the namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Primitive.

```lean
theorem slots83 {n c Z : ℕ} {F : Finset (Finset ℕ)}
    (hn : 1 ≤ n) (hF : Admissible n F) (hv : Pivot F (c+Z))
    (hz : 2*(n-1) ≤ 100*Z) :
    100*(rootedAPs F c).card ≤
      83*(∑ d ∈ apSteps n, (usable (cutIndex Z d) (apSlots n c F d)).card) + 100*(n-1)
```

The proof uses a monotone capped envelope and charges 91693311 in millionths. It applies slot_excess and discharges the analytic tail comparison. The resulting slot bound fits dense_second at t = 17.

## The other eight columns, finite verifier and analytic bounds

[ColumnScan](ColumnScan.lean) uses r = w−1. All these columns have z > 0, so w ≥ 1. At r = 0 the rectangle loses (0,1) and, when present, (1,1) and (0,2). At r = 1 it loses (0,2). Write L(r) for the lost primitive pairs after keeping the adjacent boundary pair. For r ≤ t < b,

    L(t) ≤ L(r) + (t−r)(b−r).

New crossings have first coordinate in (r,t] and second coordinate in (r,b]. Subtracting one with natural subtraction preserves this inequality. The verifier first tests the pivot including the holes. For a jump it discards the hole refund and bounds the increase per unit by the positive part of l(b−r)−100(a+1). Zero slope allows a jump through the entire remainder. The recursion accepts exhaustion of fuel only after all pivots have been covered. The table and price generator is untrusted.

[ColumnTail](ColumnTail.lean) handles heights 165 through 449 using two independent integer tests in [MiddleData](MiddleData.lean). Before crossing deletions the primitive count including AP exclusions is at least 0.304h²−4. The loss is at most 0.615r(b−r)+0.49b. The tests reuse the four-cell recurrence proved for the first column. The comparison spends 1200 units of the prefix envelope on this range.

[Drift](Drift.lean) handles heights 450 through 1599. For the six-prime sieve write the floor of a/d as a/d minus its fractional part. In the sifted product the two linear error coefficients are sums with signs of (a mod d)/d². [DriftData](DriftData.lean) verifies that each coefficient lies in [−0.5114,0.0852] by scaling by 30030². The residual product of fractional parts lies between −32 and 32 after sifting. Taking a difference of initial rectangles bounds the crossing term. Together with the previous rough-gcd bound, this proves

    reserve ≥ 0.30h² − 0.6181r(b−r) − 0.77h − 132.

For either range put u equal to the coefficient of r(b−r), x = a+1+lu r/100 and y = b−r. The bound on x+y follows from 100(r+1) ≥ zh. Applying 4xy ≤ (x+y)² leaves a quadratic in the height. Its leading coefficient, derivative and value at the left endpoint suffice. Heights ≥ 1600 use the previous analytic tail inside slot_excess.

## Family theorems for the remaining columns

[Pitch83](Pitch83.lean) proves the following bounds. For each row of the table, zN ≤ 100Z is the pivot condition. If U counts usable slots and A counts genuine rooted rows of size at least four, the theorem is 100A ≤ lU + KN. The kernel checks the monotonicity, scaled increment inequalities and upper budgets. The totals in the third column are computed from the proposed staircase jumps. Their minimality is unnecessary.

| z | l | Scaled charge | K |
|---|---|---|---|
| 2 | 83 | 91,693,311 | 100 |
| 8 | 78 | 133,960,861 | 140 |
| 11 | 75 | 136,453,682 | 140 |
| 14 | 72 | 142,909,968 | 150 |
| 19 | 67 | 150,106,859 | 160 |
| 21 | 65 | 144,682,086 | 150 |
| 27 | 58 | 142,451,413 | 150 |
| 34 | 50 | 133,560,466 | 140 |

The pitch bounds have no remaining prefix or price hypotheses.

## Simultaneous dense estimates

[MiddlePrice](MiddlePrice.lean) narrows the necessary dense range to
\(17N<200s,\ 25s<7N\), with \(N=n-1\). Both inequalities are strict. The upper exclusion uses the two-step and three-step omitter counts, the pivot displacement and the price menu. The estimate applies when there are more than N short rows. It does not discharge the complementary branch.

For a pivot at c+Z put L=c−1, B=n−c and X=L(B−Z). [AlignedStock](AlignedStock.lean) handles the aligned residue, including a pivot between consecutive sites. [StockLengths](StockLengths.lean) keeps continuous lengths in the clipped area, including the one-eighth correction. The family and the pivot in [FirstEstimate](FirstEstimate.lean) and [MiddleStock](MiddleStock.lean) are the same.

* At step d the rooted allowance is X/d² + N/d + 1. If a rooted progression exists, every genuine row at that step uses the centre residue. Otherwise a noncentral residue can use the balanced stock S, and the increment beyond the allowance is at most S−X/d². Take its maximum with the aligned stock A. The noncentral alternative is impossible at d=1 and also at d=2 without an odd omitter.
* [StockSeries](StockSeries.lean) sums the allowances through ⌊N/2⌋ using the Basel sum, an upper bound for π and the harmonic bound. It obtains 329X/200 + N + 8N²/819. The geometric increment is summed only through ⌊N/(s−1)⌋. Add sN−s²/2 for rooted crooked rows and 3N for the remaining rows.
* The second comparison uses the full nonunit stock without the subtraction of X/d². Odd parity records the existence of an actual omitter all of whose sites have odd distance from c. The compensation in this case enters with weight (100−2t)/100. The bound must hold at every price available at Z.
* [MiddleWindow](MiddleWindow.lean) shows that a violating family produces one numerical tuple satisfying both strict inequalities. Reflection preserves short-row counts, the size of the chosen omitter and its minimality. The odd flag is evaluated on the oriented family.

[AreaScale](AreaScale.lean) proves monotonicity in the length threshold and the scaling direction for the one-eighth correction. [ScaleCosts](ScaleCosts.lean) proves the separate excess comparisons under scaling by 0 ≤ q ≤ 1, assuming the stock comparison. In the first, the linear term after subtracting N(N+1)/2 is 7N/2. In the second, the linear terms include 3N−L, which is nonnegative. [ScaleBoxes](ScaleBoxes.lean) bounds a rectangle or product at the feasible point nearest the midpoint. It also accounts for the negative product terms when substituting a larger X in the first estimate. The omitter step range ends at most at 11.

[CastCosts](CastCosts.lean) proves enclosure_cast, first_positive and second_positive. The natural differences in loss4 can be cast because the two shorter truncated lengths sum to at most the longer one. [ReferenceStock](ReferenceStock.lean) bounds both sums by extending them to step 11 using nonnegative terms. [ReferenceWindow](ReferenceWindow.lean) proves dense_reference. A dense counterexample at any order n ≥ 820 would give real parameters L, Z, s with

    L ≥ 0, Z ≥ 0, L+Z ≤ 819, 17·819 ≤ 200s, 25s ≤ 7·819

satisfying ReferencePossible. The scale is 819/(n−1). Neither the omitter length nor the two distances are rounded. All columns available at the scaled displacement are valid on the original board.

### The wing term has to be combined with its quadratic charge

An attempted proof bounding the whole enclosure correction at the upper length endpoint in isolation was invalid. For example at L = 0 and Z = 409.5 the wing bound (819−s)² decreases from 749² to 748² as s increases from 70 to 71. [BoxTerms](BoxTerms.lean) proves the required inequality for the combined quantity

    enclosureCost(819,L,Z,s) − 2(819−s)² ≤ upperQ(B) − 2(819−b)².

Here b is the upper length endpoint. For the area alternative use the lower length endpoint. For the wing alternative put w = max(819−b−l,0) and δ = b−s. The actual wing length is at most w+δ, where w ≤ 819−b. Its possible squared increase is absorbed by the quadratic difference. This justifies the combined test as implemented in the manuscript.

[BoxCover](BoxCover.lean) defines Certified using the two scalar tests, infeasibility, and closed cuts along each axis. The theorem certified_sound proves that any such tree excludes ReferencePossible throughout the box. The conditional theorem dense_upper_of_coverage is instantiated below.

### Closed dense branch

[ReferenceCertificates](ReferenceCertificates.lean) proves the following in Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.

~~~lean
theorem reference_coverage : ∀ odd : Bool, Certified odd rootBox
~~~

The [exact arithmetic replay](reference_boxes.py) uses the fixed eleven steps and the first estimate without the manuscript’s extra unit. It gives 2,414 successful closed boxes for false and 380 for true, with no infeasibility discards. The respective maximum excesses divided by 819² are −70133774821/900280174510080000 and −14216539/290734080000. The generator emits split points and test choices. [GridData](GridData.lean) proves each full check by kernel reduction. Both pass_true and pass_false have empty axiom sets.

The coordinate unit is 1/Q with Q = 200·2⁴⁵. Areas at pitch d have denominator 8(dQ)². The sum uses D = 27720² and checks each division D/d² is exact for d from 2 to 11. [GridArea](GridArea.lean) proves the positive-square and clipped area comparisons. At the outer subtraction truncation can only raise the estimate. [GridSum](GridSum.lean) transports the exact pivot product with denominator 4Q² and bounds the enclosure cost with denominator 2Q². [GridBounds](GridBounds.lean) clears both tests by the positive factor 1600DQ². Each leaf checks the required lower length, upper length and coordinate bounds. The second test also checks the price and its threshold at the left pivot endpoint. Grid.check_sound proves the implication for every input tree by induction, including both children of every split. The proof does not assume the generator computes midpoints correctly.

Consequently Reference.dense_upper applies to every n ≥ 820 and Admissible n F with n−1 < (shortRows F).card. The full endpoint still requires the complementary case.

### Few short rows and the elementary small-omitter cases

[RemainingCases](RemainingCases.lean) extracts both thresholds and the omitter from the same invocation of rank_witnesses. The subfamily obtained by deleting pairs and triples satisfies SetValidNonempty. Every row omitting c is retained, including the chosen witness of size s. No claim about nonstarredness after deletion is needed.

For 400s² < 729n, [SmallBranches](SmallBranches.lean) and [SmallBudget](SmallBudget.lean) suffice if r ≤ 6, a pair is present, or there are at least two short rows. When r ≤ 6 < s the small witnesses through c lose one available site on erasing c. The remaining classes cost at most 5·5·n. In the two-triple argument a row avoiding both anchors must contain both distinct labels. The equality r = s is allowed by other_omitter.

[AnchorSlots](AnchorSlots.lean) encodes short progressions through two fixed anchors by the two indices and the length. A common pair below size 24 costs at most 2,024 progressions. [SmallStock](SmallStock.lean) uses the length-constrained stock for size at least 24. The numerical proof uses this split for 820 ≤ n < 1,200 and r ≥ 24. Otherwise it uses the logarithmic stock estimate. SmallChecks.checked is a kernel reduction over the full finite interval.

### Triple occupancy and the omitter charge

[Occupation](Occupation.lean) proves disjoint_stock and occupied_estimate for any subfamily C of F. Write I for its total intrinsic count and P for the number of intervals in F. For every natural u the bound is

    12 I + 12 u P ≤ 12 choose(n,3) + (u+1)³ + 12 un + 2 n.

The proof uses a pivot of the original family, counts triples inside actual intervals, and proves they are disjoint from the intrinsic stock. The discrete loss is in [TripleDeficit](TripleDeficit.lean) and the payment for each pair of endpoints in [TriplePayment](TriplePayment.lean). It is unnecessary to subtract the AP triples a second time.

For 729n ≤ 400s² take C to be the crooked omitters of c. Every member has size a ≥ s ≥ 39. [LossPrice](LossPrice.lean) proves that deficit at least two pays at least 2a²/5 intrinsic triples. Deficit one pays at least 7a²/30. The general sieve includes all primes, using 2, 3, 5 and the integers ≥ 7 coprime to 30. For a single deletion, the second sieve uses 6, 8, 9, 10, 15, 25 and the same coprime tail. Every integer ≥ 6 has one of these divisors by [FarDivisor](FarDivisor.lean). Both bounds use exact checks up to 160, certified reciprocal sums for that prefix, and a telescoping estimate beyond it.

[FarPrice](FarPrice.lean) counts the lost pairs of a core of k ≥ 38 sites. Off its lattice an obstructing progression forces x+d = z and z+d = y for the ordered endpoints x,y and extra site z. Charging by y costs at most k. On the lattice, if the extra site has no core point within five steps, the first neighbour in any obstructing progression forces its pitch to be at least six core steps. Residue spacing and the second sieve give the full price. These arguments bound losses for actual pairs, with no coprimality assumption about the pitch.

[LabelOverlap](LabelOverlap.lean) and [ExceptionalCount](ExceptionalCount.lean) finish the shortfall bound. An underpaid row has deficit one, core endpoints a,b, pitch d, and one extra site z on the same lattice within five steps of an endpoint. Its core spans at least 37 steps. Fix a common pivot v. Record the pitch, the truth values of a+7d ≤ v and z < a, and the residue of ⌊z/d⌋ modulo 5. If the codes agree, intersection forces the same residue modulo d. The pivot split gives both cross inequalities a+2d ≤ b′ and a′+2d ≤ b. Hence the two cores share three consecutive sites. CoreAt.excludes forbids either extra label in the other row. Equal labels are impossible, and distinct labels would be at least five steps apart, placing one in the other core. This proves injectivity.

Thus there are at most 20⌊n/37⌋ exceptions. Each costs at most 5/12 of the full price. With T = 2s² and Y the crooked omitter count, omitter_charge gives

    4 T Y ≤ 20 I + T n.

For T ≤ 5n use u = ⌈T/5⌉ in the occupancy inequality. [FewCeiling](FewCeiling.lean) establishes 27/20 ≤ s/√n ≤ 8/5 before applying few_scalar. The resulting [few_middle](ExceptionalCount.lean) is unconditional under the branch hypotheses. For T ≥ 5n the same bound on Y holds with T replaced by 5n. [FewRange](FewRange.lean) proves 4(P+Y) ≤ n²+5n and closes 1000s ≤ 77n. For 10s ≥ 3n, [FewHigh](FewHigh.lean) bounds Y by 5n, uses only pitches two and three for nonunit genuine omitters and pays the rooted rows from the first pitch column. The reflected proof in [Residual](Residual.lean) transports the upper bound on the number of short rows and uses omitter_charge in the reflected family.

For the remaining large-price case [joint_budget](Residual.lean) uses u = n. Let X count the large rooted crooked rows and G count nonunit genuine rows of size at least three. Then

    4 T |F| ≤ 4 T (G+n) + 4(T−5n)(P+X) + 20n X + 5n³ + 20n² + T n.

The n inside G+n allows the full restoration of the short rows. No injectivity between these several catalogues is required for the upper bound.

### Mixed pairs and the pivot

For a pivot c+Z let R count the ordinary intervals containing c. Let U be their union, m the size of U without c, L the number of points of U at or left of c and D the number at or right of the pivot. The endpoint rectangle has LD slots. The empty case costs zero. Otherwise L+D+Z ≤ m+2. The absent slots account for all uncovered pairs inside U without c. Indeed a pair entirely to the right of c lies in the rooted interval reaching its right endpoint. A pair with its right endpoint left of the pivot lies in the interval reaching its left endpoint. Any remaining uncovered pair determines a missing slot by its two endpoints. The original triple edges are allowed separately.

[MixedSlots](MixedSlots.lean) combines that injection with the sharp deficiency estimate and proves

    R ≤ LD,
    2 X + choose(m,2) + R ≤ choose(n−1,2) + 3(n−1)/4 + LD.

[MixedWeight](MixedWeight.lean) uses the two bounds with weights 1−(1−Z/n)² and (1−Z/n)²/2, respectively. In particular it proves

    4 n² (X+R) ≤ (n−Z)² n² + 4(n²−(n−Z)²) X + 4 n³.

[OffIntervals](OffIntervals.lean) takes w = min(Z, n−c+1−s), with natural subtraction. Every interval omitting c lies to the right and contains c+w, even when c+Z is farther to the right than the latest possible start. Encoding both endpoints in lengthSlots and applying length_count gives

    2 P + w² + (w+1−s)₊² ≤ 2 R + 2 w ((n−c+1−s)₊+1).

This clipping avoids extending a triangle formula beyond the feasible start range.

[JointIntervals](JointIntervals.lean) proves rooted_quarter and joint_intervals. Since 4X ≤ n², decreasing the displacement from Z to w weakens the weighted upper bound. The resulting simultaneous estimate is

    4 n² (X+P) + 2 n² (w² + (w+1−s)₊²)
      ≤ (n−w)² n² + 4(n²−(n−w)²) X + 4 n³ + 4 n² w ((n−c+1−s)₊+1).

The statement includes the hypotheses that c+Z is a pivot on the board and every omitter has at least s sites. LargeCase transports the witnesses, pivot and cardinals by reflection when necessary.

### Arm-sensitive stock and the large-omitter conclusion

[NonunitArm](NonunitArm.lean) proves the following in Erdos272.Nonstarred.Cutoff820.AllOrders. The upper ratio is retained for callers. Only the lower ratio is used here.

~~~lean
theorem nonunit_arm {n s c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 820 ≤ n) (hF : Admissible n F)
    (hc : c ∈ shortCore n F (s-1)) (hl : 77*n < 1000*s) (_hu : 10*s < 3*n) :
    let a : ℝ := ↑(min (c-1) (n-c))
    let q : ℝ := ↑(s-1)
    let φ := fun y : ℝ => (max 0 (y-q))^2/2 - (max 0 (y-2*q))^2/4
    ((nonunitRows F).card : ℝ) ≤
      129/200*a*(n-a) +
      (∑ d ∈ Icc (2:ℕ) 16, φ (((n:ℝ)-2*a)/(d:ℝ))) + 11/1352*(n:ℝ)^2
~~~

For each occupied step d, [ArmSite](ArmSite.lean) selects a common site v. If all rows contain c, choose c. Otherwise one of the two extreme common sites permits q steps on the side away from c, with rooted rows extending back to c. [ArmSlots](ArmSlots.lean) encodes the rows by their two endpoint distances from v in steps of d. Let L,R be the two capacities and h the positive part of min(L,R) minus ⌊a/d⌋. In the appropriate orientation the slots i<h and i+j<q are absent. Such a row would be too short to omit c and could not reach c. Thus

    2 |S_d| + q² ≤ 2 (L+1)(R+1) + (q−h)₊².

[ArmScalar](ArmScalar.lean) bounds the extra term t y−t²−(q²−(q−t)₊²)/2 by φ(y). [ArmStep](ArmStep.lean) and [ArmSeries](ArmSeries.lean) sum the rectangle and rounding costs through ⌊(n−1)/2⌋. Only the φ term is truncated, because it vanishes for d>16. The stock includes genuine triples.

[FewCover](FewCover.lean) covers the full rectangle for (s−1)/n in [0.075,0.3] and a/n in [0,0.5]. On scale Q = 10⁶, write u = Q(s−1)/n and x = Qa/n. Each leaf bounds the stock plus either the direct interval allowance or its weighted combination with the joint interval estimate. For the joint allowance, [FewCost](FewCost.lean) uses (w−u)₊² ≥ 2t(w−u)−t² for t≥0 and completes the square in the scaled displacement w. The weight α = 5n/(2s²) satisfies 1640u²α ≤ 5Q². The integral witnesses in [FewData](FewData.lean) give 256 direct and 950 joint leaves. The split proof covers both closed children at each node. The choice of a different subdivision from the manuscript is immaterial.

[FewNat](FewNat.lean) restores the natural subtractions and the linear errors. The final envelope (4859/10000 + 11/1352)n² + 17n/4 is at most n(n−1)/2 for n≥820. [LargeCase](LargeCase.lean) handles both pivot directions and combines this with the earlier ranges and the dense theorem. **large_upper** proves the required upper bound for 729n ≤ 400s² whenever c belongs to the core at s−1 and a row of size s omits c. **small_only** keeps all the original witnesses of a violation with the strict reverse inequality.

### Necessary conditions in the small-omitter case

[SupportOrder](SupportOrder.lean) chooses the first site of K by the maximum number of incident rows of size ≤r. If some such row omits it, take the second site in the intersection with that row. Any site with a different support has an omitter containing the first site, by maximality. A tied site misses the row used to choose the second. If every short row contains the first site, the core bound gives an omitter for every other site. This works for any K in F, including when r=s.

[ContactSeries](ContactSeries.lean) partitions by the first site met. Each step deletes the rows already counted and erases just that site from the board. The first list is bounded by s from the empty core at s. Every later omitter loses at least one earlier site, leaving at most r−1. [FirstWeight](FirstWeight.lean) applies the retained-board Jain count to each class. With V(b,t) = t(b−2)−choose(t,2) and C the crooked count, for every K of size at most r it proves

    C ≤ V(n,s) + ∑_{i=1}^{|K|−1} V(n−i,r−1)
      ≤ (s + (|K|−1)(r−1)) n.

There is such a K since the core at r has at most one site. The genuine AP estimate and the absence of pairs force 1000 C > 81 n² in any violation. [SmallWindow](SmallWindow.lean) combines the two estimates for every row A, using a shorter K if necessary. The result **small_obstruction** retains the common witnesses of small_only and proves

    81 n < 1000 (s + (|A|−1)(r−1)),       33 n < 1000 (r−1)².

For n≥2500, 1000s≤27n, so even one triple is impossible. At n≥14400, 2400s≤27n, giving 69n < 1000(|A|−1)(r−1) and n < 16(r−1)². In particular the normalized index ⌊120r/√n⌋ is at least 30.

### Fixed-pair costs on retained boards

For anchors u<v let the finest step of A be the smallest positive divisor d of v−u for which the full d-run between the anchors lies in A. It always exists because the two anchors suffice at step v−u.

[ClippedPairs](ClippedPairs.lean) proves **finest_shared**. Suppose every row contains this d-run. For any z shared by A and B, the step e of the intersection divides d since u and u+d are common. The intersection also forces a complete e-run in A, so d≤e. Thus e=d. The sites of A reachable by a complete d-run extending the fixed run form an AP inside A containing every shared point. Removing A therefore costs at most its private sites in deletion distance.

When the finest steps form a divisibility chain, a row with the largest step satisfies this hypothesis. After charging its private sites and deleting them from the board, the remaining rows still have the chain property. This proves **chain_deficit** by induction, and **prime_power_deficit** follows for every prime-power gap, including gap one. Both give

    ∑_{A∈S} (|A|−longest(A)) ≤ |U|−2.

The rows need only be members of the admissible family with the specified anchors, all contained in U. Neither crookedness nor any restriction on n or the clipping level is needed here.

The theorem **clipped_obstruction** also handles an arbitrary correction H. A failure of the clipped inequality on U has a nonempty subfamily T still failing on its own union. For each A in T, fewer than min(j,δ(A)) sites are private to A. Moreover some other row of T lacks the complete run at A's finest step. Otherwise finest_shared would cover the shared points by an AP, leaving at most the private sites to pay. The proof minimizes the cardinality of T among the violating subfamilies and handles a singleton by using the anchors themselves as an AP. This gives a necessary condition for failure, with no assertion that such a subfamily exists.

### Weighted first contacts and the next open implication

[WeightedContacts](WeightedContacts.lean) uses a tag to distinguish sites on opposite sides of a fixed anchor x. The side with less room receives tag one, with a fixed choice at a tie. Only gaps g with 2g<n can receive this tag. For any nonnegative integral correction f and threshold v, a list of at most t sites therefore contributes at most

    t v + ∑_{(g,i)∈gapCopies(n)} (f(g)−v)₊.

Each contact is charged on the retained board using its original gap. Earlier contacts reduce the leading count by one site per deletion. The theorem **corrected_total** carries a fixed-pair bound through both contact partitions. **clipped_total** is conditional on the single-pair estimate with the positive-part correction of bridge.cpp. A choice of v equal to the t-th largest correction is possible in numerical comparisons, but validity of the bound does not require sorting.

### Fixed-pair correction for arbitrary gaps

[BridgePairs](BridgePairs.lean) proves **bridge_pairs** in the previously proposed type. The stronger **bridge_all** permits every n and j. The main estimate Bridge.progression also works for an entire fixed progression P of step m. It uses the retained site count |U ∖ P|. For a pair u<v the gap is m=v−u. The correction of O’Keefe (4.7) is evaluated at this original gap.

Here is the argument checked in Lean. It differs from the terminal-family proof on pp. 8–11 of [O’Keefe v1](https://zenodo.org/records/25211062/files/Erdos272-v1.pdf). We use the original rows throughout. A complete step d divides m and fills the d-grid between u and v. Reserve the internal sites of all complete runs in all rows. The anchors are reserved. The primitive sites for step d number at least φ(m/d) for m/d>1. Distinct steps have disjoint primitive sites by taking a gcd with m. [Packing](Packing.lean) exposes this as layer_capacity.

* If no complete step divides all other complete steps of a row, start from the two-prime obstruction. Choose a maximal missing multiple g of its missing step among divisors of m. Its two prime extensions are still present and divide m. Every proper multiple of g dividing m is present. For p the least prime factor of m/g, write m/g = pᵃ b with p not dividing b. Then b>1, p is below the least prime factor of b, and the row uses the internal label (g pᵃ,p). For two rows with the same label the missing steps are comparable. Their common AP would force the larger missing step by the two extensions, a contradiction.
* Otherwise let d be the step dividing all complete steps. A site z outside the maximal run of step d is eligible for an exterior charge if a step k extends the fixed grid to z inside the row with dπ not dividing k, where π is the least prime factor of m. Take the least such k, and write k=e p where d divides e and p is prime. Then p≠π. The label is (e,p,side). A second row with this label would contain the nearer of the two sites by the farther extension. The intersection would provide an extension to the nearer site of step dividing e, violating minimality. This proves side_unique.
* Suppose two remaining off-run sites coincide, for principal steps d and e. Each intersection step through the shared site divides lcm(d,e) because both rows contain the full run at that spacing. The two failures of eligibility force dπ and eπ to divide the lcm. This is impossible. At m=1 the shared extension step must itself equal the principal step. No remaining site meets the reserved set, since a shared internal site forces the appropriate principal run. These facts prove clear_unique and extra_free.

[BridgeKeys](BridgeKeys.lean) charges at most j per label and pays all other deletions from disjoint sites. For each order b=m/d>1 the internal labels use at most ρ primes below its least prime factor, and the exterior labels at most two copies of each of η primes dividing b other than π. After subtracting the primitive capacity, the excess per layer is at most (j(ρ+2η)−φ(b))₊. Including unused layers is safe by nonnegativity. No terminal-family or witness-order hypothesis remains.

### Span and minimum-row refinement

[BridgeSpan](BridgeSpan.lean) proves **span_pairs**. For an upper bound N on n−1, replace the exterior cost 2j of prime p at order b by

    min(2j, ⌊(N−m)(b/p)/m⌋).

There are at most ⌊(u−1)/(dp)⌋ sites on the left and ⌊(n−v)/(dp)⌋ on the right when b=m/d. Each side belongs to at most one row. A row is paid in full if any one of its labels has allowance j. Otherwise charge its eligible sites to the actual positions available at those labels and its remaining sites individually. This distinction is necessary when the allowance is smaller than the clipping level.

[BridgeTests](BridgeTests.lean) derives **small_columns** from a violation of the target. The same thresholds, center, omitter and minimum row K are used for both partitions. It uses W₁ from Jain, the span correction with N=998 for n≤999, and the unrestricted correction for larger n. The threshold for each top-list sum is free. The numerical inequalities hold for monotone prices below fullTable through the specified column and upper bounds on the actual lowCount values. The previous bound on the total number of crooked rows caps each lowCount. There is no 2j≤b guard on these inequalities.

There are |K|−1 lists after the initial contact. If |K|<r, use at most r−2 and at most n−2 exceptions in the first partition. If |K|=r, there are no such exceptions and no genuine rows below r. In the latter case the direct comparison uses P≤S(n,r) and only the nonunit stock at r. The modified comparison in minimum_replay.py succeeded with both alternatives on all 180 boards. Its numerical success is separate from the outstanding formal geometric and coverage obligations.

### Genuine progression counts

[BridgeStock](BridgeStock.lean) proves **exact_step_stock**. For fixed step d and a common pivot, write L and R for the capacities in steps on either side. At length a the index of the pivot lies between max(0,a−1−R) and min(a−1,L). It determines the progression. Since L+R≤⌊(n−1)/d⌋, there are at most min(a,M+1−a) choices, where M=⌊(n−1)/d⌋+1. Summing gives lengthStock. The cases d=1 and d≥2 give ordinary_stock and nonunit_step_stock.

For a row of length l below r through two anchors, their index difference t divides the gap g. At most l−t placements are possible. The theorem **gap_stock** uses the three indices t, l and the index of the first anchor, so its bound is the sum over eligible t of the sum of (l−t)₊ for 3≤l<r. In particular the length-two term is excluded at t=1. The theorem **nonunit_direct** adds this to the nonunit stock at r. **bridge_nonunit** proves the minimum of the two stock bounds for rows of size at least four used by the bridge program. The Lean bounds use finite sums. Conversion to the closed triangular formulas used in C++ is still needed if those formulas are used by the certificate checker.

### Four-label packing

Theorem **scaled_low** in [ScaledLow](ScaledLow.lean) proves the bound proposed here after the fixed-pair audit. The source is O'Keefe, Lemma 10.2, page 42 of the all-orders argument. The upper bound on r in the proposed statement is redundant. In the proof, b²n ≤ 14400r² and n ≥ 14400 imply b ≤ r, so h = b−5 is available even when r is much larger.

[ScaledPitch](ScaledPitch.lean) proves a more general estimate for deficit at most u, core size at least h+1, and h ≥ 2u+2. At pitch d, let T = 1+⌊(n−1)/d⌋ and z = T+u. The bound on the number of rows is

    n + n [d ≤ n/(2h−u)] + 4(u+1)z + u⌊n/(h−u)⌋.

* Each label occurs in at most ⌊n/(h−u)⌋ rows. The first h−u starts of blocks of u+2 terms are disjoint across rows with a common label, by CoreAt.excludes.
* Take all subfamilies of more than z rows sharing a block. Every row must hit their core union, since otherwise it meets more than z disjoint label sets. The core unions meet pairwise by the same injection, since each union lies in one residue class and has size at most T. Each union is a line interval because its constituent intervals have a common point. The largest left endpoint lies in every such union. Quantifying over all subfamilies is important here. After deletion, a surviving heavy subfamily would itself have been included. An empty collection imposes no restriction on the pivot.
* A site belongs to at most two block cliques in the sense of a cover by the blocks starting and ending there. For large pitches the union of all cores containing the pivot has size at most 2h−u, so every pair shares u+2 terms, including a pitch edge. A single application of clique_labels suffices then.
* In the remaining family each site lies in at most 2z cores. For ordered pairs including the diagonal, charge a left endpoint or label of one row in the other core, in either direction, or a shared label. This gives the residual coefficient 4(u+1)z + u⌊n/(h−u)⌋ without a rounding term. The theorem scaled_pitch_sum includes the selection of actual longest progressions from admissibility.

The reciprocal sum in scaled_series uses the harmonic bound from Mathlib, a rational partial sum for exp(10), and the tangent inequality for log. At u=4 this gives

    L = 1/h + 1/(2h−4) + 20(11+5/h)/14400 + 4/(h(h−4))

as a bound on the fraction of long crooked rows, with denominator n².

### A one-dimensional scaled comparison

The numerical proof in [ScaledNumbers](ScaledNumbers.lean) replaces the two-dimensional subdivision on page 43. It proves a sufficient strict inequality, without asserting the exact maximum reported for the old rectangles. Use normalized counts C and P for crooked and ordinary rows. Take the largest b in [30,120] with b²n ≤ 14400r². The lower endpoint exists by small_obstruction. Put α = b²/80000 for b ≥ 54 and α = 0 otherwise. Let D = 5C − 5/14400 − 4L. The required inputs are

    αD + (9/10)P ≤ 1/6 + (9/10)³/12 + 2/14400,
    D ≤ (21/20)(27/2400 + (b+1)²/14400)  when b < 120.

Multiply the second by 9/50 − α and add. That multiplier vanishes at 120. Dividing by 9/10 and adding back 1/14400 + 4L/5 gives C+P < 3378/10000 for each of the 91 integers b. The proof works for arbitrary real P, so there are no gaps between values of the ordinary-row density. The theorem Scaled.passed uses exact rational arithmetic checked by the kernel. The nonunit stock and integral rounding of 9n/10 are in [ScaledStock](ScaledStock.lean).

### Divisor correction

[ScaledFactors](ScaledFactors.lean) and [ScaledDivisors](ScaledDivisors.lean) give a direct proof of the correction needed by this comparison. Write t for the number of distinct prime factors of g. For m dividing g, the primes counted by ρ are disjoint from the prime factors of m. For even m, the minimum prime of g is removed from the factors of m. Thus a summand is bounded by

    (5(t+ω(m)) − φ(m) − 10 [2 divides m])₊.

For t ≤ 7, a positive summand forces m ≤ 560 by m ≤ (ω(m)+1)φ(m). This last estimate follows by inserting the largest prime in the Euler product and using the lower bound on its rank. Summing over every m from 2 to 560 gives 704, 995 and 1334 at t=5,6,7. These sums require no enumeration of boards or families. The checker computes the distinct prime count and totient simultaneously. Its trial division is justified up to 560 by the minimum prime factor square bound. The lower bounds on g for t=6,7,8 are 20790, 270270, 4054050 respectively, using only the distinct odd factors after 2. This proves 20 H₅(g) ≤ n throughout the scaled window.

### Rank estimate for the scaled prices

Write a for the row size, k for its longest progression length, and I for its number of intrinsic triples. The only scaled price needed is 50I ≥ 9 a² min(5,a−k) when a ≥ 54. Here are the details of the calculation in [ScaledRank](ScaledRank.lean).

1. Put f(k) = runValue k. The forward difference f(k+1) − f(k) equals the totient sum over 2 through k. Bounding φ(2j) by j and φ(2j+1) by 2j yields 8f(k) ≤ k²(k−2) by a simultaneous induction distinguishing the two parities. The sharper bound for odd k saves k−2.
2. If 8f(k) ≤ v(k−2) then 32 choose(a,3) ≤ 32 I + (a−1)²v. The case k ≤ 2 is immediate because there are no good triples. For k ≥ 3 this follows by clearing the integer quotient in plainRank. The sufficient condition 15v+672 ≤ 80a implies 10 I ≥ 9 a².
3. For k ≤ 16 use v=232 by run_ratio and f(16)=402. The exact values f(17)=481, f(18)=576 and f(19)=677 permit v=257,288,320 respectively. The sufficient size thresholds are 57,63,69. At (a,k)=(56,17) keep the full (a−1)². The remaining small intervals use (a−k)k² ≤ 4I and the chord bound on a².
4. For k ≥ 20 and 5k² < 24a, the parity estimate suffices since a ≥ 84. If 5k² ≥ 24a and k ≤ a/4, the quarter sieve gives the full price. In the range a/4 ≤ k ≤ a/2 use 16k(a−k) ≥ 3a². Above a/2 split the deficit at 6 and 15. When at most six sites are missing, 7k ≥ 6a pays the price per missing site.

This argument avoids a weighted rank table for the scaled branch. The finite comparison uses different prices.

### Scaled branch closed without a tail assumption

[ScaledReduction](ScaledReduction.lean) retains the witnesses supplied by small_obstruction. The first size threshold supplies a pair for all rows shorter than r and the Jain count gives at most n−2 crooked exceptions. For the other crooked rows let M be the sum of min(5,deficit). The pointwise inequality 5 ≤ min(5,deficit)+4 [deficit ≤ 4] gives D ≤ M/n². The row prices give αn M ≤ I, where I is the total number of intrinsic triples over all crooked rows. In the nonzero price range this uses b²n ≤ 14400r² and |A| ≥ r. The occupancy bound at ⌈9n/10⌉ supplies the first comparison. For b < 120 maximality gives 14400r² < (b+1)²n. Taking the threshold ⌊n/20⌋ in the corrected contact bound now gives the second comparison. The argument does not use an upper bound on n.

For t ≥ 8 distinct prime factors, at most (t+1)10t positive terms can occur, each at most 10t. Twenty times this cubic bound is no larger than the product lower bound for g, by induction starting at 8. Thus Scaled.all_corrections holds on the entire range. The exact theorem in [ScaledWindow](ScaledWindow.lean) is

~~~lean
theorem exact_cutoff_14400 (n : ℕ) (hn : 14400 ≤ n) :
    ExactValue n (n.choose 2 + 1)
~~~

The combined proof uses no external price premise and no computational oracle. It does not settle the smaller orders.

### Pitch-dependent finite cliques

[FiniteClique](FiniteClique.lean) proves the width t used by both finite programs. For every q ≥ 2 dividing d, (t−1)(q−1) > u. A finer intersection with pitch d/q and t common block terms would consume more than u outside sites. With equal pitch the full component property puts the entire intersection in the core. Consequently distinct rows in a clique cannot share labels and a clique of crooked rows has at most n−t members.

[FiniteLabels](FiniteLabels.lean) proves the two bounds on the multiplicity of a fixed label, giving γ of Section 22.5. A core of size at least k supplies k−t+1 starts. The starts are distinct both on the board of length n−(t−1)d and, separately, on each of the at most min(d,n−(k−1)d) eligible residue lines. Here t is the first width, with no exceptional rows.

[FiniteSites](FiniteSites.lean) proves the site bound fz when a block lies in at most z chosen cores. Choose a k-term subblock through the site in each row. Use the earliest start as the origin of the pitch coordinates. Group the start indices into bins of width k−t+1. Each bin ends at a common block start for all its members. The board length and the requirement of containing the site bound the number of bins by c and 2+⌊(t−2)/(k−t+1)⌋ respectively.

[FiniteOverlap](FiniteOverlap.lean) counts ordered core intersections including the diagonal. Removing the row with latest start costs at most 2w−1 ordered intersections. At exactly w rows the trivial w² bound supplies the base case. [FiniteCharges](FiniteCharges.lean) bounds the complementary ordered pairs. If at most v labels per row lie on the eligible sites U, the two directed bounds on label-to-core incidences are vw and vz+(t−1)g per row on average. The latter follows by shortening each core at its right end and counting contacts removed from the opposite direction. Shared labels cost at most u(g−1) per row. Thus for M ≥ w the test is

    M² + M + w² ≤ (2w + D)M + w,
    D = 2 min(vw, vz+(t−1)g) + u(g−1).

This is the quadratic before taking the square root in direct.cpp and bridge.cpp. All equalities here use natural numbers with explicit side conditions. The counting result alone does not supply the sharp bounds on z or on labels outside the eligible lines.

[FiniteAssembly](FiniteAssembly.lean) proves **finite_pitch** for a fixed collection of selected cores at pitch d. It constructs a k-term subblock through each requested core site and defines the shortened core by the starts of its t-blocks. This gives the site, label, and shortened-core bounds from the selected layouts, admissibility, a bound z on block cliques, and an upper bound v on the number of labels in the eligible union per row. The result uses the board-wide value γ for g. Restricting to fewer lines requires the smaller value min(γ,ℓπ) in the program.

[FiniteExterior](FiniteExterior.lean) proves **long_core_block** and **CoreAt.exterior**. An ordinary interval of length at least max(td,n−(k−t)d) contains a consecutive t-block of any chosen k-term subblock. When the interval starts to the right of the core start, take its first core site by integer division. The two length conditions leave t sites both in the core and in the interval. Thus every label of a crooked owner lies outside all such ordinary intervals, by the width-specific exclusion.

### Ordinary stock and interval frames

[FiniteStock](FiniteStock.lean) proves **ordinary_union_stock** with the requested hypotheses. For one length i, distinct nonempty ordinary rows have distinct starts. Pairwise intersection puts all starts in the first interval. All starts except the last lie outside the last interval. This gives both bounds i and |U|+1−i on any containing set U. Summing the smaller bound works for the actual union, without any assumption on the common intersection of the subfamily.

[FiniteFormula](FiniteFormula.lean) verifies the three triangular numbers in S(n,k) for every positive k. The proof takes the difference on raising k by one and handles k>n separately. [FiniteResidue](FiniteResidue.lean) gives **length_transfer** for the actual rows of length at least m. In particular, the presence of shorter rows is harmless. To certify N as a lower bound on the length-L union, either N=0 or check

    S(n,m) + S(N−1,L) < p + S(n,L).

Here p is a lower bound on the count of length-at-least-m rows. Monotonicity gives the result from just the predecessor evaluation. On each side of the pivot, all sites between two exterior sites on that side are exterior. The two pieces cost at most d−1 each in rounding. This proves the per-line bound min(T,1+ceil(E/d)) for positive E and zero when E=0, for exterior sets on one residue line. For a whole clique use **BlockClique.exterior_cap** with **transfer_union**. The optional **exterior_price** corollary assumes every ordinary row has size at least m.

### Cut labels and the boundary estimate

[FiniteCuts](FiniteCuts.lean) sends the actual endpoints to (l,r+1−c). Right labels use the cut at x−c and left labels use the transposed grid at x. A row with a core [a,b] is nonfar when some start is at most b−w and some end is at least a+w. Under k≥2t−1, the two thresholds overlap. A label outside every interval immediately supplies a cut. If all labels are interior and a+w≤c, any label at or left of c would be in an interval seeing t consecutive core terms. Thus the minimum label is right of c. Any interval ending before it has to meet the core. Intervals reaching it cannot see the full block. Together these facts give a cut with witness b. The reflected case uses the maximum label and witness a+w−1. **IntervalFrame.cuts** applies repeated_cut to both sets simultaneously.

[FiniteCaps](FiniteCaps.lean) works with selected core starts, their full lengths, and a shared t-block. The no-far test follows from p>S(n−rp,L), where rp=(k−t)d+1. A far row would force the union into a board with at most n−rp sites. The general argument below is a different estimate from the archived compression of surviving labels.

Suppose there is a far-left row. All interval starts exceed rp and the common block starts before the first interval start z. All cores satisfy the right endpoint test since every interval has length at least td. Discard the first w possible starts beginning at z. At most w(n−rp) intervals are lost. The survivors are contained in a board of size at most n−rp−w. At most j(j+1)/2 of them omit fewer than j sites, by counting their two endpoint gaps. Thus, whenever

    w(n−rp) + j(j+1)/2 < p,

one survivor J has length at most n−rp−w−j. Every far-left core misses J, so its owner has a label in J. Every nonfar owner has a cut label. The chosen labels are distinct across owners. Counting the labels outside J by the cut bound proves

    |C| ≤ cutCap(n,p,w) + max(0,n−rp−w−j).

Reflection handles a far-right row by swapping the two endpoint distances. With no far row one can take J empty. This estimate bypasses the need for a second compression argument after deleting nonfar labels. The replay takes the minimum with the exterior bound, using the trivial bound n if p≤w(n−rp).

### Finite price columns

[FiniteData](FiniteData.lean) stores 156 candidate rows in base 65536. A kernel check verifies local monotonicity in both indices, the bound 7200 min(5,i), and all pairs 7≤a≤199, 2≤k<a, in five batches. At each pair the checker uses the largest applicable row and deficit indices. A successful first comparison avoids evaluating the weighted ranks. [FinitePrices](FinitePrices.lean) proves that the recurrences compute the totient sums, sieve and valid rank charges. For a≥200 the previously proved scaled inequality gives at least 7200 min(5,a−k). Consequently **Fees.table_price** proves the proposed lower bound on fullTable for all n≥820, 7≤b≤162 and 1≤i≤7. This certifies lower bounds. It makes no optimality claim for these prices.

### Interval certificates

[FiniteIntervals](FiniteIntervals.lean) proves the enlarged-board triple budget, the two updates at a column, and the implication from a consecutive list of certified ordinary-count intervals to the family upper bound. A list entry gives a lower endpoint and a bound for the crooked count valid from that endpoint. At each step the next required point is one above the last point paid for by the current bound. The final step must pass the upper endpoint. The count includes the one possible short row separately. The theorem requires the price, weight, ordinary, nonunit and low-count inputs where applicable. The arithmetic program alone does not discharge the list premises. **finite_label_lines** sharpens the multiplicity of a given label to the smaller of the board-wide bound and the bound from the selected residues.

### Residue lines and large cliques

[FiniteAssembly](FiniteAssembly.lean) groups starts on one residue line in bins of k−t+1 consecutive possible starts. The last represented start in a bin supplies a common t-block. This gives the bound c times the clique limit per line. A pair with overlapping cores has starts on the same residue line, yielding the linear estimate when combined with the off-core pair budget.

The large-clique argument takes the exterior set V as the common set of eligible labels. Suppose every line meets V in at most v sites. Each row contains at most v+u of these sites since its own core is on one line. A clique of more than v+u owners therefore forces every row to meet its core union. Two such unions must meet, since otherwise the second clique could put only v labels in the first core union. The proof uses the maximum of the leftmost sites of these unions to get a common point for every heavy subclique, including ones that might survive deletion. This is the finite form of the pivot argument and allows a different width from u+2.

The combined bound **restricted_pitch** takes the minimum of three upper bounds. With b residues, clique limit z, g=min(γ,bc), w=fz and the off-core charge D, these are bcz, cz+D and the integer upper root with a floor of w. The square-root proof includes w=0. For w>0, the completed square only needs to be bounded if 2M exceeds 2w−1+D.

### The finite low-deficit count

[FiniteLow](FiniteLow.lean) proves **FiniteSelection.removal** and **FiniteSelection.split_lines**. For the first bound remove owners whose cores contain the pivot of the heavy unions, charging at most fX owners. The remaining cliques have size at most min(X,v+u). For the second, if a heavy clique exists, isolate its residue. All other lines spend a label outside their own union and each of their cliques has at most min(X,v) owners. Indeed, the owners have distinct labels in the heavy union. If there is no heavy clique, use the smaller clique limit immediately. Both bounds apply together. In the program B=z and Z=min(X,v) since t≤T and v≤T.

**pitch_charge** constructs the eligible labels by complementing the long union. The count for one line follows by intersecting that complement with the line and applying exterior_line. For every candidate clique the argument uses the same lower bound p on rows of size at least m. It transfers p to both length cutoffs and takes the better of the exterior and cut bounds. The residue set has size min(d,n−(k−1)d), with residue zero included when the full set of residues is available.

**finite_low** selects actual longest cores from the deficit bound, proves the pitch range from the first and last sites, and sums the resulting charges. Its inputs are admissibility, 2u+2≤m, a minimum size m for crooked rows outside E, a lower bound p on the number of ordinary rows of size at least m, and a predecessor test for each proposed exterior union size N(d). The triangular inverses J(d) can be arbitrary. The cut code tests their relevant inequalities before using them. N(d)=0 is always valid but often too weak. The theorem covers the active guarded branch of L. When m<2u+2 the numerical program uses a trivial cap instead.

For the arithmetic application one still needs to derive the exact ordinary count passed to each stage. In the early minimum case, rows shorter than r share a pair. The ordinary rows of length at least four and less than r then have at most triangleSum(r−2) choices in total. For size i there are at most i−1 placements containing the pair. In the late minimum case there are no such rows. The s stage uses length_transfer directly. The nonunit count comes from nonunit_direct and nonunit_step_stock after enlarging the board. These reductions must be connected to the same witnesses as small_columns.

### Next Lean target

For the numerical weight comparison, [WeightedContacts](WeightedContacts.lean) defines gapPrice by a threshold and a sum of excesses. A first step towards efficient table verification in a proposed FiniteWeights.lean is the following single-index version. Use the namespace Erdos272.Nonstarred.Cutoff820.AllOrders, import BridgeTests and open Finset.

~~~lean
theorem gap_price_eval (n t v : ℕ) (f : ℕ → ℕ) :
    gapPrice n f t v =
      t*v + ∑ g ∈ Ico 1 n, (f g-v)*(if 2*g < n then 2 else 1)
~~~

The strict inequality matters at the antipodal gap. Compute each correction at a given gap by adding the divisor contributions. Select the threshold as the t-th largest entry, counting the duplicated gaps. An upper certificate only needs the sum of excesses at the proposed threshold. Prove the endpoint bounds for both contact lists at the same minimum row, using the span correction up to 999 and the unrestricted correction thereafter.

The remaining computational task is to implement efficient kernel reductions of the stock, correction and pitch calculations, certify each column update used at a left endpoint, then check complete coverage of the orders, threshold indices, minimum-size alternatives and ordinary counts. A useful reduction is to cache by the actual arguments of each pitch sum. The order coverage proof must compare a lower bound for the target at the small end with the family estimates on the enlarged board. The external replay is a source of candidate witnesses only. The endpoint remains open.

## Integer price intervals and the 982-record update

The new finite work uses `Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized` and its subnamespace `Fiber`. Keep the old exact cutoff 14400. The real-family reduction is for arbitrary admissible F, with the same r,s,c,K through both price stages. The base of these local changes is 991eb318fb1800dc6a2464197325d479c324766f.

### Proved in Lean

* [NormalizedTree](NormalizedTree.lean) proves the affine endpoint rule after clearing the actual board square. Each checked interval covers its right endpoint. A continuation may assume a strict lower bound except when its starting price is zero. At zero the initial prefix need not cover anything. The final positive stock cap rules out the residual case at a leaf.
* [NormalizedData](NormalizedData.lean), [NormalizedChecks](NormalizedChecks.lean), [NormalizedStock](NormalizedStock.lean) and [NormalizedSupply](NormalizedSupply.lean) preserve the initial 983-record calculation as a regression. The kernel checks its domain, splits, terminal comparisons, first weight, stock cap and intrinsic supply bounds. The supply comparison uses exact integer endpoints and a polynomial bound on the remaining orders. It does not assume monotonicity of the rounded supply.
* [NormalizedContacts](NormalizedContacts.lean) proves `gap_price_eval`, including the strict half-span test, padding and the lower-endpoint inequality. The exact unscaled increment is (n−l)(B+(A−1)²). [NormalizedFamily](NormalizedFamily.lean) proves the common-pair loss by injecting short intervals into length and offset, the actual missing-stock inequality, the occupied-triple supply bound, and the transfer to the larger board. [NormalizedColumns](NormalizedColumns.lean) proves the original normalized two-stage recurrence.
* [FiberTree](FiberTree.lean) and [FiberData](FiberData.lean) check both replacement trees. There are 225 direct nodes and 289 wide nodes. Every interval has an admissible stage, advancing price, valid column and mask. The first-stage mask for a second-stage record cannot select a level past the last legal first-stage column. Only the actual order determines the integer price interval. The top-level result `Fiber.window` requires `Verified`.
* [FiberColumns](FiberColumns.lean) proves the exact conversion to integer bounds, backward propagation of selected bounds by inclusion, the strict affine test, floor updates and the two-stage reset. `Fiber.back_bound` requires monotonicity of the actual owner counts, established by `Normalized.low_mono`. The selected upper bounds may be nonmonotone. The fallback for an unselected suffix is the initial crooked bound. A negative signed numerator in the upper update can safely be clamped at zero since the actual count is nonnegative.
* [FiberStock](FiberStock.lean) reindexes the length sum by distance from the upper end. It proves monotonicity of the stock difference even for a moving cutoff max(m,n−w). Only one comparison at the predecessor of the proposed union size is needed. [FiberFamily](FiberFamily.lean) applies this result to the actual union of long ordinary rows. Its `line_bound` uses both exterior pieces and their two rounding errors, giving the sharper floor (E+2d−2)/d for E positive. The two exception budgets, `family_valid` and `Witness.contact` hold for actual families.
* [FiberCorrection](FiberCorrection.lean) proves `fiber_pairs` for every column. The argument keeps only layers realized by an individual row. Each such layer subject to the full-prime-power deduction removes a distinct internal ticket. A collision with a charged hole would force the missing run by the AP intersection of the hole owner and the realizing row. Using arbitrary runs in the reserved union here would lose the second row. Summing the removed costs together with the actual bills permits the extra j to be subtracted together with the totient before taking the positive part. This handles negative individual values of ρ−e without truncating the intermediate difference. The three finite spans are 839, 998 and 1498. Above 1499 the span contribution is bounded by 2j per remaining prime.
* [FiberSteps](FiberSteps.lean) groups consecutive steps with equal quotient and evaluates the truncated length sum for each anchor separation. [FiberBudget](FiberBudget.lean) checks all orders of an interval given an explicit table. Its `passes_sound` theorem requires validity of the chosen weight and low-count bounds. It allows a different winning column on each board.

### Limits of these checks

The normalized and integer checkers have different semantics. No successful normalized endpoint comparison is used as proof of an integer comparison. The external code is used to find witnesses only. In particular no hash, console transcript or external program result appears as an assumption of the mathematical endpoint. The current proof does not yet instantiate every comparison in Lean.

### Fixed starts and the far bound

[FiberFar](FiberFar.lean) proves `fixed_start`, `ambiguity_sum`, `far_sum` and `far_inversion`. Write the ordinary union in zero-based coordinates of length N. For start i let V i contain the occupied ends, T the selected internal right labels and R x the right endpoint of the corresponding core. If the least end is e, a second end x in T must satisfy i ≤ R x < i+w. Every other second end is disjoint from the unselected prefix through e. The number of pairs charged to such ambiguities is at most w times the size of T. An early prefix of at least w+1 unselected sites and a late prefix of at least i+F then give

    ∑ i < N, |V i| ≤ w*(n−ρ−w) + tri(n+1−M−w)

with natural subtraction. Here F is the number of far owners and M is the total clique size. The last triangle includes zero when the upper index would be negative. The strict predecessor test gives M≤n−w−j.

[FiberGrid](FiberGrid.lean) and [FiberOwners](FiberOwners.lean) now supply these hypotheses. One can take a larger set T and avoid counting the far owners explicitly. Write b for the least start after orienting the board. Take N=n+1−b and include in T all right cuts on the remaining board, even those beyond the last occupied end. The first w+1 sites and all sites through the pivot are excluded. For a late interval J consider each core end q. If q<b+w then J misses the core and must contain one of its labels. Otherwise choose the least label in the oriented coordinates. Either it lies below b or the interval starting at b excludes it, forcing it strictly beyond the pivot and b+w. It is then a right cut with witness q. Injectivity follows from the common block.

Consequently M ≤ b−1+|T|+|J ∖ T| in board coordinates. Use the nonnegative remainder M−(b−1)−|T| for F in the counting lemma. It gives the required prefix because all sites preceding J are unselected. This argument allows the assignment to depend on J. It needs no consistency between injections at different starts.

[FiberDichotomy](FiberDichotomy.lean) proves **clique_alternatives** for actual block cliques. A left far owner forces the shared block to start before b, which gives every owner the end test. A right far owner gives the same argument with the coordinates reversed. The proof uses the actual interval endpoints in the original family for both orientations. When neither type occurs it applies the existing cut theorem to the entire clique. The far branch gives both 4|S| ≤ (n+1−ρ)² and |S| ≤ w(n−ρ−w)+tri(n+1−M−w) for the chosen ordinary intervals S.

### Transferring the cuts across a board range

[FiberLift](FiberLift.lean) proves the midpoint stock comparison and the two endpoint transfers. For a length cutoff h with 2h ≤ x+1, four times the stock plus 2h(h−1) is within one unit below (x+1)². Write p for the guaranteed count at the lower endpoint x and q for the actual count at n. The common missing-stock bound gives

    4p + (n+1)² ≤ 4q + (x+1)² + 1.

The rectangle transfers because ρ≥1, so 2ρ(n−x) absorbs the parity error when n>x. For the active ordinary cut put z=floor(sqrt(4(p−w(x+1−w))−1)). The stock bound implies z<x+1−2w. The square of z+n−x therefore lies strictly below 4(q−w(n+1−w)). This compares the square roots without assuming monotonicity of rounded stock ratios. The equal-endpoint case follows by integrality.

[FiberCut](FiberCut.lean) combines the dichotomy with the transfer. Both **upper_cut** and **lower_cut** bound the full clique. The lower comparison uses N only in the far branch. The strict predecessor test there is w(N−ρ−w)+tri(j)<p. When the guard excludes the far branch no triangle test is required. If the lower-end cut is inactive, retain the previous owner bound.

### Packing with both endpoints

[FiberPacking](FiberPacking.lean) proves **selected_bound**. Each nonempty pitch group contains an actual k-term core, hence x=max(l,1+(k−1)d)≤n. For the exterior witness one can use either the enlarged board N or the actual board n and the moving stock difference lifted from x. The proof keeps that choice of board for all labels used on the line and then packs on N. The cut proof independently uses the actual board or the enlarged one. Only the resulting bound on the same clique is combined with the exterior bound.

The proof takes a numerical missing-stock bound Δ at n, a pitch certificate for each d and an upper bound on the sum of the pitches. The forced lower count uses the loss at N, while Δ uses the loss at n. These can differ in the rooted and wide cases. The early direct stage uses the common-pair bound in both places. All 3,527 selected levels of the archive passed the external recomputation of these bounds. The numerical witnesses have not yet been verified by Lean.

### Assembly and exact outstanding type

[FiberAssembly](FiberAssembly.lean) proves `Witness.allowance_bound`, `Witness.header`, `Witness.weight`, `Witness.stage`, `Witness.pending` and `certificate_obstruction`. For each order and family the proof retains the center and the smallest row. It converts selected low-count caps and the corrected gap-price comparison into integer column inputs and invokes `passes_sound`. The target is P+C+G ≤ choose(n,2), since at most one short row costs at most the final +1. The proof uses positivity of C to remove the truncated natural subtraction in the final budget.

### Direct headers

[FiberRanks](FiberRanks.lean) checks all possible gaps g from 1 through 998. For each, at least one of the following two representatives has at least as many divisors as g in every prefix 1 through i, simultaneously for 0≤i≤32.

* For g<840 use 720 or 420.
* For g≥840 use 720 or 840.

The representatives may depend on the gap. [FiberGap](FiberGap.lean) lifts prefix domination to the actual weighted sum by summation by parts. The weights are nonincreasing even after the deduction at separation one. Since 420 divides 840, the two tests combine. For a≤34 and 720≤z≤998, **max_gap_eq** proves

    maxGap a z = max (gapSum a 720 (a−2)) (gapSum a h (a−2))

where h is 420 if z<840 and 840 otherwise. In a board of size n the gap cutoff z equals n−1. Using the unrestricted ceiling throughout would spoil five header comparisons in the arithmetic regression.

[FiberRate](FiberRate.lean) proves the alternative stock evaluation by full summation over pitches and its equality to the grouped quotient code. [FiberDirect](FiberDirect.lean) verifies the strongest proposed header at each direct order and lower threshold in small kernel reductions. [FiberHeaders](FiberHeaders.lean) proves **direct_headers**. Every direct node is covered, including those with no price intervals. The generator is untrusted and may safely propose a header that is stronger than necessary. The separate inclusion test checks all actual labels against these verified bounds.
### Remaining numerical statements

[FiberCertificates](FiberCertificates.lean) uses three propositions in the namespace Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.

~~~lean
def DirectRows := ∀ g ∈ direct, g.tree.all NumericRows
def WideRows := ∀ g ∈ wide, g.tree.all NumericRows
def WideHeaders := ∀ g ∈ wide, g.tree.all (fun b => headerRange b = true)
~~~

**WideHeaders is proved.** The 289 wide nodes use 211 distinct tuples of lower order, upper order, minimum row length and requested budget. [WideFormula](WideFormula.lean) computes the threshold-four stock by splitting the step sum and counting the tail by quotient. [WideBase](WideBase.lean) checks the shared values for orders 1000 through 14399. [WideSavings](WideSavings.lean) proves that the saving from omitting lengths below a is nondecreasing in the order. It suffices to check the threshold-specific saving at the first order of each run. [WideData](WideData.lean) checks 1,565 runs, of which 1,460 use a positive saving. [WideHeaders](WideHeaders.lean) checks that every actual node has a plan with exactly its required parameters. The check covers empty interval lists as well as internal nodes.

**DirectRows** and **WideRows** cover 485 and 497 intervals respectively. Each interval must admit a table with the indicated first weight, numerical stage witnesses and scalar comparison on the full range. The fee function can be defined to be Fees.column. Each selected level needs the pitch witnesses, the maximum missing-stock comparison and the sum test of NumericLow. Unselected positions are justified by inclusion. The direct first stage may use the cheaper common-pair loss, the other stages can use the difference of stocks. Use the actual order for the missing-stock calculation and the upper board for the embedded forced count.

For the higher contact columns it suffices to give thresholds at just two arguments of gapPrice, B and A−1. Those are the only arguments used by padded. The two arguments can coincide. For each fixed correction board, column and threshold, reuse the sum of excesses via gap_price_eval. The strict test at half the board must be retained.

**Conditional Lean theorem.** [RowAssembly](RowAssembly.lean) supplies wideHeaders to exact_of_numbers. Its theorem exact_of_remaining takes only DirectRest and WideRest besides the order bound. Each remaining row has the same requirements as before, except for a guard excluding intervals with stage zero and last column one. [RowOne](RowOne.lean) verifies those intervals separately, seven direct and seven wide. Their 1,035 and 3,068 scalar comparisons include every order of each interval. The complete catalogue below supplies the other 968 intervals and 275,452 order visits.

[RowScalar](RowScalar.lean) proves monotonicity in the available budget. Changing this budget leaves the state of the recurrence unchanged. The checker first tries the rounded lower bound from the header and falls back to the exact budget. In an external regression, using only the rounded lower bound failed on 1,453 direct and 3,056 wide visits with the proposed tables. These failures concern the shortcut alone.

### Contact support on the finite range

[RowCorrection](RowCorrection.lean) proves that each correction for a gap m in 1 through 14399 and a column j ≤ 7 is supported on the same 48 possible divisors. Write c for the number of distinct prime factors of a divisor b. The product bound in ScaledDivisors gives at most five distinct prime factors of m. The prime factors of m below the least prime factor of b are disjoint from the factors of b. Thus their count plus twice the number of factors of b left after erasing the smallest prime of m is at most 5+c. For even b the first count is zero and the second contribution is exactly 2(c−1).

For b > 420 the bound b ≤ (c+1)φ(b) forces φ(b) > 70. For 2 ≤ b ≤ 420 the kernel checks every remaining exclusion using the proved totient recursion. The same test applies to the clipped and unclipped formulas because clipping and the full-factor deduction can only decrease each summand.

The theorem weight_ok then reduces a higher weight to two excess sums. They correspond to B and A−1, with respective multiplicities 1 and A−1. The proof requires consistent thresholds if these two arguments agree. The second copy of a gap is counted only when twice that gap is strictly smaller than the upper board size.

[RowEval](RowEval.lean) proves that the list-based calculation of the excess equals the sum in the contact proof. The implementation takes distinct prime divisors below the least prime factor of b and the prime divisors of b other than the least factor of m. Both lists have proved membership and uniqueness. The kernel checks the short list of divisor indices for duplicates. A bound at a concrete threshold still requires evaluating or otherwise bounding the excess.

### Numerical pitch certificates

[RowCharge](RowCharge.lean) bounds the positive quadratic root by comparing the discriminant with a square. The strict inequality rejects any proposal whose distance from the midpoint saturates at zero. The restricted count can also be bounded by either of the two linear expressions. A split certificate bounds the contribution on the other lines separately.

[RowPitch](RowPitch.lean) proves that the recursive clique width is the original supremum. The exterior test uses the predecessor of the proposed minimum union size. The cut test checks the near square, then either excludes the far case by a strict inequality or provides the triangle at the smallest required index. Each pitch packet uses 16 bits each for the exterior and clique bounds, then 32 bits each for the other-line contribution and the total charge. The kernel checks the decoded values. The proof of low_sound takes the bound on missing stock over the whole range and the exact sum test over all pitches, and establishes NumericLow.

### Verified complete row catalogue

[RowFast](RowFast.lean) verifies a calculation that precomputes the primes below each divisor's least factor. For b dividing m, a positive rank means that the least prime of m is strictly smaller than the least prime of b. Erasure then leaves every prime factor of b in the side sum. Rank zero forces the two least prime factors to agree. This removes the need to factor the full gap at every evaluation. The cache proof compares all gap values in each used range with this calculation before reusing them for each excess sum.

[RowComplete](RowComplete.lean) uses a conjunction indexed from one through the actual last column. Its stage proof requires every selected bound and every weight, including the rooted stage when used. Both mask and last column are taken from the interval. The final lookup uses the lower price modulo 257 for indexing. Membership in a bucket establishes nothing by itself. A successful match must agree on the box, all interval fields and the header goal. The proofs of directRowsDone and wideRowsDone establish this lookup for both trees and consume the proved headers.

[Main](../Main.lean) proves upper_820_window via upper_of_numbers and combines it with exact_refined_tail. The [kernel audit](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50700963354/job/156449490930) accepted exact_cutoff_820. The dependent types quantify over the original Admissible predicate. The two numerical trees carry no remaining hypotheses.

The 485 direct and 497 wide intervals account for 279,555 order visits. The kernel checked the active weights using 805 distinct excess sums and the 3,527 selected caps using 298,548 pitches. The separate two-column test cases in RowTwo also passed. They overlap the full replay and are counted only once in these totals.
