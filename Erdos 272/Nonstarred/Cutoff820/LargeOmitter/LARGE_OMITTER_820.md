# Large omitters at order 820 — proof reduction and exact checks

## Scope

Let F be a family of distinct nonempty subsets of [820] with nonempty AP intersections between distinct members. Suppose a point has a shortest omitter of size s in [83,438]. Here an omitter is a member missing the point. Using the counting inequalities cited below, the calculation gives |F| < 334791. The desired bound is 335791. This is a proposed proof using external results, not a Lean certificate. The programs check the numerical implications and the pitch table, not the cited combinatorial lemmas. The result concerns n = 820 only.

Source: Devin O'Keefe, *A sharp bound for families with arithmetic progression intersections*, [v1](https://doi.org/10.5281/zenodo.25211062), §§4, 6, 9–11, especially pp. 39–40 and 44–50. We use intermediate estimates, since the unrestricted conclusion by itself does not give our target. All notation below is local. A genuine row is an AP and a crooked row is any other member. Translate the chosen point to zero. Put N = 819, n = 820, H = N(N+1)/2 + 1. All pairs and triples are rooted, and no singleton is possible. Let p,T be their counts.

## Few short rows, p + T ≤ N

Remove pairs and triples. Every omitter remains. The minimum size is now at least four. The counting estimates below need pairwise AP intersections and an omitter of zero. They do not require the remaining family to have empty total intersection. In particular a common point elsewhere would not invalidate the counts.

Use §10.2, (10.3)–(10.5), including the joint bound following (10.5). In the source notation t = 2s²/5 > n, u = n, α = n/t, σ = (s−1)/n, and x is the shorter root arm divided by n. The input threshold s ≥ 27√n/20 holds. Set

    Φ(y,σ) = (y−σ)₊²/2 − (y−2σ)₊²/4
    v = min(1/4, σ−σ²/2)
    g = (129/200)x(1−x) + Σ_{d=2}^{10} Φ((1−2x)/d,σ)
    A = 1−x−σ−2(1/4−v),   D = 1/2+2v
    K = 1/4 + max_{w≥0} [Aw−Dw²/2−(w−σ)₊²/2]
    j = min(v+x(1−x)+Φ(1−2x,σ), K).

Higher terms vanish since σ ≥ 1/10. The maximum occurs at max(0,min(A/D,(A+σ)/(D+1))). In (10.4) the normalized nonunit stock is ≤ g+11/1352, the joint count ≤ j+2/n, and the rooted crooked count ≤ v+1/n. Substitution, including the term (α+1/4)/n, gives

    |F| ≤ N + n² [g+j+α(1/4+v−j)+11/1352+2/n+5/(4n)].

Here N restores every removed row. The 2/n covers the convex combination of the two counting errors. In particular we retain the published 11/1352 rounding error without rescaling it.

For a box use the smallest σ and largest v. The g and ordinary terms increase with x by ∂Φ/∂y ≤ y/2. K decreases in x and increases in v since its objective has derivative 2w−w² in v at the maximizing w ∈ [0,1]. Increasing σ decreases the objective. Use the left x endpoint for K. The resulting j is ≤ v+1/4, so α may be increased to its upper endpoint. See short() in check820.py.

## Many short rows, p + T > N

If p ≥ 2 all omitters share two points. Otherwise T ≥ N. The graph of triples on the N exterior points then contains a cycle. Choose one edge xz on the cycle. Every omitter contains both ends, misses x and contains its two cycle neighbours, or misses z and contains its two cycle neighbours. By the sparse bound attributed to Wu in O'Keefe Lemma 4.3 each class has at most N−2 crooked rows. In the cycle case p ≤ 1. In both branches p+y ≤ 3N, where y counts crooked omitters. This avoids the degree averaging in (11.3).

Reflect so a common integer pivot of all row spans is at Z ≥ 0. Such a pivot exists by interval Helly. Write L for the left arm, B=N−L, 0 ≤ Z ≤ B, X=L(B−Z). Any ordinary omitter is positive. Split according to whether an odd-site pitch-two omitter exists (odd=True). These are the two parity cases of §11.2.

Use board units, with A(i,j,t) = ((i+j−t)₊²−(i−t)₊²−(j−t)₊²)/2. Define

    A_d = A(Z/d,(B−Z)/d+1,s−1/2)+1/8
    S_d = A(N/(2d)+1,N/(2d)+1,s−1/2)+1/8
    Zstock = Σ max(A_d,S_d)
    G = (129/200)X + 8N + Σ max(A_d,S_d−X/d²).

Both sums run from d=2 through floor(N/(s−1)). Set S_2=0 unless odd=True. These are §11.6 stock estimates in counts, with log(820/3)<6. The first-contact bound from Lemma 4.3 is s(n−2)−C(s,2) ≤ sN−s²/2. Thus the first estimate is

    |F| ≤ G + A_1 + X + N+1 + sN−s²/2 + 3N.

For the second estimate use the missing-edge capacities of §§11.2 and 11.5. With m missing edges and Q the number of enclosing pairs, set

    E = ((N−s)²−N)/2 − min(A(Z,B−Z,s), (N−s−L)₊²/4)
    V = N²/8−B²/16−N in the odd case, 0 otherwise.

Then m−Q ≥ E. Indeed m ≥ C(N−s,2) and Q ≤ A(Z,B−Z,s). With ordinary omitters let τ be the number of positive sites outside their common interval. Among the L+τ sites outside this interval only pairs crossing the two positive wings can be edges or enclosures. There are at most τ²/4 such pairs. Hence m−Q ≥ max((N−s)²,(L+τ)²)/2−N/2−τ²/4. Minimize at τ=max(0,N−s−L). Without ordinary omitters Q=0 suffices.

For any applicable discount θ and pitch constant K1 in §11.5 the second bound is

    |F| ≤ H + Zstock + 3N − L + (K1+3θ/4)N − θE − (1−2θ)V.

To see the constant, start from C(N,2) possible rooted triples. Outside Q discount each missing edge by θ, with the extra even-even saving in the odd case. The single-deficiency refund is at most 3θN/4. The interval allowance (11.4) costs at most Q+1+B. Adding the pitch excess K1 N and subtracting H leaves 1+B−(N+1)=−L. This derivation uses no unrestricted-target rounding. For s above the source's comparison range the same counting inputs apply directly: the upper cap there limits its numerical search. Here the stock uses the actual s and for s>410 no nonunit genuine omitter exists. The pitch and missing-edge bounds impose no upper cap on s.

In many() use the smallest L,s for stock, and project the balanced rectangle point onto the allowed first-arm interval. This maximizes A at fixed arm sum by symmetry and concavity in that arm. Maximize X at the smallest Z by projecting (N−Z)/2 onto the L range. G is nondecreasing in X since the total subtracted slope is ≤ 129/200. Use the largest s for the first-contact term and for the lower bound on E, except that the area subtracted there uses the smallest s. For fixed L, y²/2−min(Q,(y−L)₊²/4) increases with y ≥ 0. The smallest L gives the weakest wing bound and smallest V. Only discounts valid at the smallest Z are used. The two estimates are simultaneous, so take their minimum.

## Replay and remaining work

Run from the directory containing these files.

    python3 check820.py
    g++ -O3 -std=c++17 pitch820.cpp -o pitch820
    ./pitch820

The Python program subdivides inclusive integer boxes until the upper bound is strictly below H−1000. None means few short rows, False and True are the other two cases. It uses exact fractions for decisions. The decimal in the final column is for display only. At the reviewed run the respective terminal counts were 313, 506 and 333. Boxes wholly outside L+Z ≤ N are discarded. Partial boxes are bounded from above. The C++ program checks (11.5) directly for 3 ≤ a+b ≤ 819 and 0 ≤ w ≤ b, bounding each pitch independently before summing. Its nine outputs are in hundredths of a row. All fit the published table.

For Codex, first prove the cycle split, the two box monotonicity lemmas and exact replay. In parallel with the arithmetic review, audit the actual-family inputs. The sharp arbitrary-board Wu bound (Lemma 4.3) is used in the first-contact count, the cycle count and the §10.2 input. The repository's additive divisor estimate cannot simply replace it in the few-short-row estimate. Also audit the intrinsic triple price and ordinary coverage in (10.3)–(10.4), the rectangular stock counts, Lemmas 6.1 and 6.3, the opposite-parity discount and the assignment of absent intervals. Neither executable proves these facts. Do not mark the endpoint complete on the strength of these programs. General orders and smaller s need separate arguments.
