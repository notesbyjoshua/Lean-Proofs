# The nonstarred maximum for all n ≥ 820

**Computer-assisted proof draft.** Write D = C(n,2)+1 and N=n−1. The proposed theorem is that every family of distinct nonempty subsets of [n] whose distinct members intersect in nonempty arithmetic progressions, with empty total intersection, has size at most D. The opposite inequality follows from the construction below. Here C(a,b) denotes a binomial coefficient. This is a proof using cited lemmas. The executable checks certify the numerical inequalities, leaving the combinatorial arguments to mathematical review. No Lean verification is claimed.

Sources and notation

- [Jain, counting through a progression](https://github.com/samyakj5/erdos-272/blob/cd0016da42eb77faf23d53c9d095d169919e4c42/paper/tex/pairs.tex#L32-L115), lemma labelled lem:pairs-fixed. O’Keefe credits the sparse bound to Wu.
- [O’Keefe v1](https://doi.org/10.5281/zenodo.25211062), abbreviated OK. We use intermediate inequalities only.
- [Bie, near-star theorem](https://github.com/notesbyjoshua/Lean-Proofs/blob/e86fdf122d7d0da63bb4631524583db538d6c960/Erdos%20272/Nonstarred/Cutoff820Audit/MANUSCRIPT_820.tex), thirty-percent deficit regime.

A row is a member. Genuine means an AP, crooked means any other row. Ordinary means step one. A singleton would force a common point. The family of all pairs and triples through one site together with its complement is admissible, has empty common intersection and contains N+C(N,2)+1=D rows.

For each site take the minimum size of a row missing it. Write s and r for the two largest minima at distinct sites, with ties allowed. Equivalently if H_j is the intersection of rows of size at most j (empty collection gives the board), x belongs to H_j exactly when its minimum exceeds j. Thus r is the first level with at most one site and s the first empty level. Fix c attaining s. We have 2 ≤ r ≤ s. Apply the near-star theorem with h=n−s if 10h≤3n+2. Its assumption holds for every omitter by definition of s. Otherwise N−s≥0.3N−0.4, which is the only consequence needed. We use just this structural theorem from the earlier manuscript.

## 1. First contacts on a retained board

Jain’s lemma bounds the number of crooked rows through a fixed progression A of length at least two by the number of sites in their union outside A. In particular, for a pair in a retained board of size b the bound is b−2. Deleting sites never changes their coordinates.

If the rows through x avoid i prescribed sites and meet a list of t remaining sites different from x, divide by the first hit, numbered from zero. In class j, the pair consisting of x and that hit has i+j exclusions. Consequently the crooked count is at most

    V_i(t) = t(n−2−i) − C(t,2).

In particular the rooted crooked count is at most V_0(s), using a shortest omitter of c. This removes the additive divisor-chain error entirely.

For AP stock use S(L,k)=Σ_{j=k}^L min(j,L+1−j) and stock(k)=Σ_d S(⌈n/d⌉,k) over d ≤ N/(k−1), by OK Lemma 2.1. For fixed d all genuine rows have one residue and share a pivot on that line by interval Helly, giving the stated count by length. Rows shorter than r share a pair of gap g. An AP of length j containing that pair has the points t steps apart for t dividing g, with at most j−t placements. Thus genuine rows of size at least three number at most

    G(r) = stock(r) + max_g Σ_{1≤t≤r−2, t divides g} [C(r−t,2) − 1_{t=1}].

At r=2 the stock includes pairs and remains an upper bound. The same argument bounds genuine nonunit rows of size at least four by G(r)−S(n,r) when r ≥ 4.

## 2. Small omitters, 20s < 27√n

Put s′=⌊√(729n−1)/20⌋. 

If a pair row exists, it meets every row. If s>2 that pair contains c. If s=2 choose either endpoint instead, since all sites have omitter size two. Count crooked rows through the first endpoint by V_0(s) and those through only the other by V_1(r). The latter minimum is at most r even in a tie. The pair rows themselves number at most N since intersecting edges form a star or a triangle.

With no pair row, suppose r ≥ 4 and there are at least two triples. They all share a pair containing c. Rows missing both sites must contain the two distinct labels of two triples, so at most n−4 such crooked rows exist by Jain on the n−2 remaining sites. The two preceding classes have the same bounds as before. Both situations therefore give

    |F| ≤ G(r)+N+V_0(s′)+V_1(r)+n−4.

Now suppose there are no pairs. For a minimum row K of size a ≤ r, order its sites by OK Lemma 5.1. In detail, choose first a site with inclusion-maximal support among rows of size at most r. Every site with different support is missed by some such row through the first. If a second site has equal support, some row of size at most r misses both since |H_r| ≤ 1. Place a site of K hitting this row second. All later sites of matching support miss that same row. Thus each nonfirst site has an omitter containing an earlier site. The available list after deleting earlier sites has at most r−1 entries, even if the witness itself has size r. This works for r=s too.

Partition crooked rows by their first site in K, then by their first hit in its omitter. For r≤3 this gives G(r)+V_0(s′)+Σ_{i=1}^{r−1} V_i(r−1). For 820 through 999 extra.py checks both bounds against D. At n≥1000 count genuine rows of size ≥3 by stock(3) instead. Both cases are bounded by

    stock(3)+N+max(4n,V_0(s′)+V_1(s′)+n).

Check through 1999. From 2000, stock(3) ≤ (329/800)n²+n(1+log n) by summing (n/d+2)²/4 up to N/2 and using Σ_{d≥2} d⁻²<129/200. After division by n² the total is at most 329/800+11/2000+2.7/44 < 1/2−1/4000 by monotonicity.

### 2.1. No pairs, at most one triple and r≥4

Delete the possible triple and keep all original witnesses. In a group [l,n] embed unchanged in the upper board. New sites have minimum equal to the minimum row size, at most r, so the two largest minima are preserved. Write C for remaining crooked rows, P for ordinary rows and G′ for other genuine rows. We check C+P+G′≤J=C(l,2)−1, enough even on restoring the triple.

Let δ denote the number of deletions to a longest AP and W_j an upper bound on the sum of min(j,δ) over crooked rows. Use the two successive first contacts above. Through a prescribed pair the deletion distance to a progression containing the pair is at least δ. For j=1 use Jain. For j>1 add the pair correction H_j(g) to the number of available sites outside the pair (see audit below). For each first list index i=0,…,r−1 take t=s for i=0 and t=r−1 otherwise. Add V_i(t) and the t largest corrections in the multiset for gaps 1,…,N and 1,…,⌊N/2⌋. No larger gap repeats from a fixed site. Extending lists by nonnegative allowances is safe. In bridge.cpp replace s by s′.

An intrinsic triple has arithmetic hull not contained in its owner. It occurs in no other row, since any AP intersection containing the triple includes the hull. Put D3(n)=C(n,3)−⌊N²/4⌋. When P≥p the available non-AP triples are bounded by OK (10.1) as

    T(p)=D3(n)+⌊min(0,(u+1)³/12+un+n²/4+n/6−up)⌋,  u=max(0,⌊√(4p)⌋−1).

Let a_j(b) be the lower intrinsic count for size ≥b and δ≥j derived below. Let L_i(b,p′) bound the number of crooked rows of size ≥b with δ≤i when at least p′ ordinary rows have size ≥b. This uses OK §22.5 on the subfamily of all rows of size ≥b, including any rooted ones. For b<2i+2 use n³, capped by the crooked bound.

Use two partitions of C into an exceptional part of size at most e and rows of size at least b.

- b=r, e=n. Rows below r share a pair. Use p'=max(0,p−C(r−1,2)), since the shorter ordinary rows contain that pair.
- b=s, e=V_0(s). Take rooted rows as exceptions. Use p'=max(0,p−S(n,4)+S(n,s)), by the length-by-length interval count.

For either partition, abbreviate L_i(b,p') by L_i and a_i(b) by a_i. Each exceptional row pays at least one clipped unit. Count each deficit below j by summing indicators δ ≤ i. Count intrinsic triples similarly by telescoping their prices. For each j through the applicable maximum,

    j C ≤ W_j + (j−1)e + Σ_{i<j} L_i,
    a_j(C−e) ≤ T(p) + Σ_{i<j} (a_{i+1}−a_i)L_i.

The L_i may be capped by any established upper bound on C. Take the minimum including W_1, called Cmax(p). Given G′≤g, all P from p through min(Pmax,J−g−Cmax(p)) are covered. Advance to one past this endpoint. The checks require no monotonicity of the chosen multiplier, only that each bound holds whenever P≥p.

- **820–999, direct.cpp.** Use both partitions, g=G(r)−S(n,r), Pmax=min(S(n,4),S(n,r)+C(r−1,2)). Start at max(0,J+1−g−W_1). Use j≤7 and the divisor enumeration below. All r≤s≤s′ with r≥4 are covered by 45 groups and 69,672 tested intervals.
- **1000–14399, bridge.cpp.** Use the first partition alone, Pmax=S(n,4), p′=max(0,p−Pmax+S(n,r)), and g=min(G_4,G_r+C(r,3)) where G_k=stock(k)−S(n,k). Indeed at length i<r the positions of the common pair determine a progression, giving at most C(i,2) choices. Start at zero, use j≤5 and (4.7). There are 187 groups and 35,449 intervals.

Both programs use W_1 alone when r<7. If a current bound already handles every remaining P, subsequent refinements are unnecessary.

### 2.2. Orders n≥14400

Use the scaled argument of OK §10.5, with the same deletion of at most one triple. Write B=14400. Partition by b=⌊120r/√n⌋ and j=⌊1024P/n²⌋. Thus 0≤b<162 and 0≤j≤256. Put p=j/1024, p⁺=min(p+1/1024,(B+1)²/(4B²)), a=⌊√(4096j)⌋/1024. From (10.1) at u=an and the nonunit stock sum,

    T/n³ ≤ T′=min(1/6,1/6−ap+a³/12+2/B),    G′/n² ≤ 129/800+11/B.

First contacts give W_1/n²≤w=27/2400+(b+1)²/B and W_5/n²≤(1+7/576)w. For the latter, compress the t distinct primes of a gap in order to the first t primes, decreasing totients and preserving the coefficients in (4.7). Only φ(d)<10t contributes. scaled.py enumerates all such compressed exponents up to t=10, dividing by at least max(B,1+primorial(t)). For t≥11 use φ(d)≥√(d/2) by prime powers, giving numerator ≤2(10t)³, whose ratio to the primorial decreases.

For b<30 take C/n²≤w. Otherwise set h=b−5, R=T′/(9b²/(50B)). OK Lemma 10.2 gives the following bound L on the number of rows of size ≥r with δ≤4 divided by n², since cores have length ≥r−4≥h+1. Use log B<10 and monotonicity.

    L=1/h+1/(2h−4)+20(11+5/h)/B+4/(h(h−4)).
    C/n² ≤ min(w,1/B+min(R,(4L+min((1+7/576)w,R))/5)).

Indeed use prices a_i=9ir²/50 for i≤5 in the two telescoping bounds, with ≤n short rows. The maximum of the resulting sum with p⁺ and the nonunit bound over 41,634 rectangles is 1167158005813381/2347820384256000 < 1/2−5/(4B). This suffices after restoring the triple.

## 3. Large omitters, 20s ≥ 27√n

All pairs and triples contain c. Let p and T count them respectively. Let y count crooked omitters. Translate c to zero.

### Few short rows, p + T ≤ N

Remove pairs and triples. Every omitter remains. The minimum size is now at least four. The counting estimates below need pairwise AP intersections and an omitter of zero. They do not require the remaining family to have empty total intersection. In particular a common point elsewhere would not invalidate the counts.

Write λ=2s²/(5n). At λ≤1 put z=s/√n. By OK (10.4) with α=1, rooted crooked count ≤ns and g≤129/800, it suffices to check

    5/(12z²)+z⁴/75+z/28+129/800+11/1352+11/(4·820) < 1/2.

The final error includes 5/(4n), restoration of N rows and the target correction of 1/(2n). The expression is convex on [27/20,8/5] and passes at both ends.

For λ>1 apply §10.2, (10.3)–(10.5), including the joint bound following (10.5). In the source notation t = 2s²/5 > n, u = n, α = n/t, σ = (s−1)/n, and x is the shorter root arm divided by n. The input threshold s ≥ 27√n/20 holds. Set

    Φ(y,σ) = (y−σ)₊²/2 − (y−2σ)₊²/4
    v = min(1/4, σ−σ²/2)
    g = (129/200)x(1−x) + Σ_{d=2}^{16} Φ((1−2x)/d,σ)
    A = 1−x−σ−2(1/4−v),   D₁ = 1/2+2v
    K = 1/4 + max_{w≥0} [Aw−D₁w²/2−(w−σ)₊²/2]
    j = min(v+x(1−x)+Φ(1−2x,σ), K).

For σ≥1/16 all higher terms vanish. For σ<1/16 use the full sum instead, bounded by 129/800 since Φ(y,σ)≤y²/4. The maximum occurs at max(0,min(A/D₁,(A+σ)/(D₁+1))). In (10.4) the normalized nonunit stock is ≤ g+11/1352, the joint count ≤ j+2/n, and the rooted crooked count ≤ v+1/n. Substitution, including the term (α+1/4)/n, gives

    |F| ≤ N + n² [g+j+α(1/4+v−j)+11/1352+2/n+5/(4n)].

Here N restores every removed row. The 2/n covers the convex combination of the two counting errors. In particular we retain the published 11/1352 rounding error without rescaling it.

For a box use the smallest σ and largest v. The g and ordinary terms increase with x by ∂Φ/∂y ≤ y/2. K decreases in x and increases in v since its objective has derivative 2w−w² in v at the maximizing w ∈ [0,1]. Increasing σ decreases the objective. Use the left x endpoint for K. The resulting j is ≤ v+1/4, so α may be increased to its upper endpoint. For σ≤1/16 use j≤v+1/4, v≤1/16. In the remaining range increase α to min(1,5/(1640σ²)). With restoration and target correction an error of 11/1352+19/(4·820) suffices. general.py checks 329 closed boxes by rational bisection, covering all σ∈[1/16,1] and x∈[0,1/2].

### Many short rows, p + T > N

If p ≥ 2 all omitters share two points. Otherwise T ≥ N. The graph of triples on the N exterior points then contains a cycle. Choose one edge xz on the cycle. Every omitter contains both ends, misses x and contains its two cycle neighbours, or misses z and contains its two cycle neighbours. By the sparse bound attributed to Wu in O'Keefe Lemma 4.3 each class has at most N−2 crooked rows. In the cycle case p ≤ 1. In both branches p+y ≤ 3N, where y counts crooked omitters. This avoids the degree averaging in (11.3).

For s≤17N/200 count at most stock(3)+V_0(s)+3N. From 2000 on, divide by n² and use 329/800+12/2000+0.085−0.085²/2 < 1/2−1/4000. Below 2000 the only exception is n=841, s=71, with excess 44. At every pitch d≥13 the line has ≤65 sites and every such genuine row must be rooted. With arm lengths a,b in pitch steps, at most (a+1)(b+1)−1−[a>0]−[b>0] rooted slots have length at least three. Summing the saving over d=13,…,420 and minimizing over the 841 roots gives 609 (extra.py).

### Intermediate range 0.085 ≤ s/N ≤ 0.502

Reflect so a common integer pivot of all row spans is at Z ≥ 0. Such a pivot exists by interval Helly. Write L for the left arm, B=N−L, 0 ≤ Z ≤ B, X=L(B−Z). Any ordinary omitter is positive. Split according to whether an odd-site pitch-two omitter exists (odd=True). These are the two parity cases of §11.2.

Use board units, with A(i,j,t) = ((i+j−t)₊²−(i−t)₊²−(j−t)₊²)/2. Define

    A_d = A(Z/d,(B−Z)/d+1,s−1/2)+1/8
    S_d = A(N/(2d)+1,N/(2d)+1,s−1/2)+1/8
    Zstock = Σ max(A_d,S_d)
    G = (129/200)X + 8N + Σ max(A_d,S_d−X/d²).

Both sums run from d=2 through floor(N/(s−1)). Set S_2=0 unless odd=True. These are §11.6 stock estimates in counts, shown at N=819, with log(820/3)<6. The first-contact bound from Lemma 4.3 is s(n−2)−C(s,2) ≤ sN−s²/2. Thus the first estimate is

    |F| ≤ G + A_1 + X + N+1 + sN−s²/2 + 3N.

For the second estimate use the missing-edge capacities of §§11.2 and 11.5. With m missing edges and Q the number of enclosing pairs, set

    E = ((N−s)²−N)/2 − min(A(Z,B−Z,s), (N−s−L)₊²/4)
    V = N²/8−B²/16−N in the odd case, 0 otherwise.

Then m−Q ≥ E. Indeed m ≥ C(N−s,2) and Q ≤ A(Z,B−Z,s). With ordinary omitters let τ be the number of positive sites outside their common interval. Among the L+τ sites outside this interval only pairs crossing the two positive wings can be edges or enclosures. There are at most τ²/4 such pairs. Hence m−Q ≥ max((N−s)²,(L+τ)²)/2−N/2−τ²/4. Minimize at τ=max(0,N−s−L). Without ordinary omitters Q=0 suffices.

For any applicable discount θ and pitch constant K1 in §11.5 the second bound is

    |F| ≤ D + Zstock + 3N − L + (K1+3θ/4)N − θE − (1−2θ)V.

To see the constant, start from C(N,2) possible rooted triples. Outside Q discount each missing edge by θ, with the extra even-even saving in the odd case. The single-deficiency refund is at most 3θN/4. The interval allowance (11.4) costs at most Q+1+B. Adding the pitch excess K1 N and subtracting D leaves 1+B−(N+1)=−L. This derivation uses no unrestricted-target rounding. 

In many() use the smallest L,s for stock, and project the balanced rectangle point onto the allowed first-arm interval. This maximizes A at fixed arm sum by symmetry and concavity in that arm. Maximize X at the smallest Z by projecting (N−Z)/2 onto the L range. G is nondecreasing in X since the total subtracted slope is ≤ 129/200. Use the largest s for the first-contact term and for the lower bound on E, except that the area subtracted there uses the smallest s. For fixed L, y²/2−min(Q,(y−L)₊²/4) increases with y ≥ 0. The smallest L gives the weakest wing bound and smallest V. Only discounts valid at the smallest Z are used. The two estimates are simultaneous, so take their minimum.


**Uniformity in n.** The displayed stock formulas above use 819 as reference scale. To use them at any N≥819, first divide all counts by N² and replace every length by its ratio to N. Thus in A_d and S_d a unit becomes e=1/N, the rounding term becomes e²/8, and the pitch limit becomes ⌊1/(s/N−e)⌋. All three changes increase the upper bounds as e increases. The logarithmic allowance in G is at most (log((N+1)/3)+2)/N ≤ 8/819 by differentiation. In the first comparison subtract (1+e)/2 for the target and combine the negative linear term with the positive 4e before increasing e. In the second comparison E/N² and V/N² decrease as e increases at fixed ratios, and all remaining linear errors have nonnegative coefficients. Thus take e=1/819 and multiply through by 819². The program uses real lengths in those units, with closed boxes split by rational midpoints. It skips only boxes with L+Z>819 throughout. The comparisons pass on 2,570 boxes without the odd omitter and 406 with it.

### Range s/N > 0.502

No nonunit omitter can be genuine since ⌈n/2⌉≤N/2+1. Write Q also for its cardinality. Use

    p+y ≤ N+1+4m/N,        m−Q ≥ m/2−N/4.

For the first inequality, when p≥2 and at least two omitters exist their common intersection is an AP containing the p pair labels, since it is the intersection of their traces on one fixed omitter. Apply Jain to this progression. A sole omitter is harmless since p ≤ s. Otherwise p≤1 and T≥N. Delete vertices of original degree at most one, losing at most one edge per vertex. The remaining edge density per vertex is at least T/N. Averaging endpoint degree sums on edges by Cauchy gives an edge xz with original degree sum ≥ 4T/N. Both original degrees are at least two. At most N−2 crooked omitters contain both. Those missing x contain all its neighbours. Two or more have a common AP containing those neighbours and contribute at most N−1−deg(x) by Jain. Allow one extra if this class is a singleton and the degree is N−1. In fact that singleton would contain every exterior site except x. Using the weaker bound N−deg(x) on each side gives y ≤ 3N−2−4T/N = N+4m/N.

For the second inequality take the intersection K of ordinary omitters, if any. Among the b exterior sites outside K, only pairs crossing its two positive wings can be triple edges or enclosures. There are at most b²/4 such pairs. Enclosures are missing edges. Thus m−Q ≥ C(b,2)−b²/4 ≥ Q−N/2. Average this with m−Q itself to obtain the stated estimate. Without ordinary omitters Q=0.

Use the first discount column in the pitch table, θ=0.14 and K1=1.20. Keep p+y instead of 3N and discard the nonpositive left-arm contribution. Then

    |F|−D ≤ 1.305 N + N+1 + 4m/N − 0.14(m/2−N/4).

The right side is 2.34N+1−(0.07−4/N)m. Since m≥C(N−s,2)≥(0.3N−0.4)(0.3N−1.4)/2, division by N² gives a negative bound at 819 that decreases thereafter. This exhausts all branches.

## 4. Audit of inputs and replay

Run `bash run.sh` in this directory with Python 3.10+ and g++ with C++17 and undefined-behavior sanitizer support. See replay.txt. The square-root routine corrects the floating seed by integer comparisons. All stopping tests use integers or rational numbers. The computations check necessary numerical inequalities, without generating candidate families.

### Pair and divisor estimates

The first-contact argument only needs a union bound from Jain. In the degree argument the common intersection of two or more omitters sharing two prescribed sites is an AP because the traces on one omitter are APs containing these sites and finite APs are closed under nonempty intersection. Thus the entire common progression is eligible for the same lemma. No density assumption on the remaining sites is used.

For the smaller boards direct.cpp uses OK Lemmas 4.1, 4.2 and the unreserved version of 4.4, with only the pair marked. For a gap g enumerate all divisor ideals I containing 1. Count M minimal excluded divisors with at least two distinct prime factors. Every such divisor divides lcm(I), since its proper divisors do. For each q take the maximum over I and zero of

    qM − Σ_{b∈I,b>1} φ(b) + min_{π prime dividing g} Σ_{b∈I} Σ_{p prime dividing b,p≠π} min(2q,⌊(998−g)(b/p)/g⌋).

Take zero at g=1. At each divisor in increasing order, allow inclusion exactly when all immediate parents are present. This gives all ideals by induction. Extra ideals without two primes can only weaken the bound. The choice of π may include primes outside I by the witness argument of (4.2). The exterior span is at most 998−g even after deletions. This uses the full span and only the remaining site count for the leading term. In the larger finite range bridge.cpp uses the simpler (4.7), assigning each missing divisor to its quotient by its least prime, then dropping negative summands.

### Intrinsic triples and the few-row bound

For size a and longest AP length k, prices.py takes the maximum of the consecutive-pair, prime sieve and rank estimates of OK §7. Consecutive pairs each give ≥a−k intrinsic triples with overlap at most a−2. For a site outside the longest AP use the sieve U(k) from §7. An index pair producing a common prime divisor of the two distances lies in one residue class. In coprime coordinates a unit-step hull meeting the core at spacing D>1 is charged to the unused sieve term for a prime dividing D. When D=1 that hull would extend the core.

For good triples, split by maximal runs at their hull pitch. Each length u contributes f(u)=Σ_{d=2}^{u−1}(u−d)φ(d), while Σ(u−2)≤⌊(a−1)²/4⌋=A over these runs by counting AP triples. Convexity of f gives the first rank bound. For the weighted bound put D=(k−1)h−a+1>0. The program rounds up the least nonnegative v with

    v(u−2)+f(k)((u−1)h−a+1)₊ ≥ D f(u)   for 3≤u≤k.

Each consecutive run edge belongs to one run at its spacing. Summing rank weights (h−i)₊ over all pairs at rank gap i thus gives a valid upper bound. The two fee generators minimize over k≤a−j and then over all sizes ≥b. For a≥256 use 0.19 min(j,5)a², deliberately capping even the sixth and seventh columns at five units. Indeed for k²≥5a use 2(a−k)k²/9 at the two endpoints √(5a), a−min(j,5). For smaller k, a good triple at its hull pitch uses two mixed parity pairs, so 2f(k)≤⌊k²/4⌋(k−2). Subtraction leaves at least a³/96−a²/2. The tests also check the 0.18j rate for 30≤a≤255, j≤5. No finite table of Proposition 7.1 is assumed.

For (10.3), extra.py verifies the two sieves through 255, the reciprocal tails and the constants at 256. For at least two deletions use the endpoint estimates of §10.2. For one deletion off the core grid only midpoints can spoil a triple. On the grid with gap ≥6 any obstructing gcd has a divisor in the second sieve. For gaps 2 through 5 the first sieve gives ≥7t/12, t=2s²/5. In each orientation and pitch these cores form at most two groups sharing edges, by separating starts before the earliest end from the rest. The latter starts span at most five steps. Within each group the distinct extra sites lie beyond the greatest end, giving at most five owners. The loss is at most 20(N/s)·5t/12≤tn/4. This checks the hypotheses after deleting pairs and triples.

### Joint rooted count after (10.5)

Here is a check of the sensitive inequality involving K. Write X for exterior pairs covered by rooted genuine rows and C for rooted crooked rows after deletion. Then 2C+X≤W=C(N,2)+⌊3N/4⌋ by privacy and Lemma 6.1. Let w be the absolute pivot displacement for ordinary rows divided by n, and θ=(1−w)²/2. When rooted intervals occur, denote their maximum arms by a₀,b₀, directing b₀ toward the pivot. In their bounding rectangle every uncovered pair among those arms requires a distinct absent slot. Indeed all same-side pairs are covered by the extreme rows and an uncovered mixed pair cannot have its positive endpoint before the pivot. So for the rooted ordinary count F,

    F−θX ≤ (a₀+1)(b₀−nw+1)−θC(a₀+b₀,2) ≤ n−nw+θN/2.

The second inequality uses a₀(b₀−nw)≤(a₀+b₀−nw)²/4≤θ(a₀+b₀)²/2. When F vanishes the last bound is automatic. Add θW+(1−2θ)(n²v+n) to bound F+C. The ordinary omitters contribute at most n²A(w,b−w,σ)+nw with b=1−x, since the extra column has height nw. Now W+N/2≤n²/2. After subtracting the normalized error 2/n the result is bounded by v+(1/4−v)(1−w)²+A(w,b−w,σ). If b≤σ the maximum occurs at zero. Otherwise the expression decreases weakly beyond b−σ. Expanding on the initial interval and relaxing w gives exactly K. The argument uses no common-intersection hypothesis on the reduced family.

### Clique calculation, OK §22.5, pp. 160–163

This is the most intricate imported argument. Here is the correspondence with L in both C++ files. No edge-clique or label-total refinement is used. Use m=b from the price partition, u=i from L_i, H=n and the paper's first kind of clique, with index 1. Thus e=J_1=0 in that section. For each pitch let k=m−u and t=t_1. The guard m≥2u+2 gives k≥t. In a shared block of t terms a finer intersection pitch d/q needs (q−1)(t−1)>u extra sites. At step d a common label would extend the core. Thus labels are disjoint within each clique. An ordinary interval containing t consecutive core terms likewise misses every label.

- The first length cutoff guarantees t terms by the two endpoint tests, or by length td if the interval is internal. Invert S by binary search to bound the exterior size X and then the per-line label count v. The second cutoff only uses length max(m,td). Its cut estimate requires k≥2t−1 and positive forced count P′. The proof in §22.5 compresses j cuts towards a common point at a loss of at most wj intervals, w=(t−1)d. Inverting P′≤⌊(n+1−j)²/4⌋+wj up to the first violation gives cut(). The minus one inside the square root permits equality.

  To see the cut condition, call a core [A,R] nonfar when R−w≥a₀ and A+w≤b₀, with [a₀,b₀] the interval union. If every interval starts by R−w and ends at or after A+w, all labels are exterior and hence cuts. Otherwise reflect to have a start beyond R−w. Since k≥2t−1, A+w≤R−w is left of the common pivot. The intervals starting by R−w exist and exclude interior labels up to the pivot. If interior labels occur take the least one x. Every interval ending below x must hit the core and so starts by R. Every interval ending at or above x contains x and therefore starts after R−w. At a merge of these two sides, duplicated starts lie in a range of width w−1. Earlier identifications preserve the order of pending sides and cannot stretch distances between starts. Thus at most w intervals are lost per compression, also for the reflected cuts. Labels chosen in a clique are distinct.
- When a far core can occur, use the **larger** of the no-far bound and the far-core estimate. In zero-based coordinates, reflecting to place far cores on the left forces all interval starts ≥r′=(k−t)d+1. Hence P′≤S(n−r′,L) is necessary. At most wB′ intervals have starts in the first w columns, with B′ the larger endpoint-rectangle root. After their removal compress one distinct cut label per nonfar owner. The loss is at most w times the cut bound on n−r′ sites, giving Q in the code. If Q>0 at least one surviving interval has length ≤board size minus j, for the least j with C(j+2,2)≥Q. All far owners meet it in distinct surviving labels. Restoring the nonfar owners gives n−j. The program checks the integer inverse directly.
- Shortening cores by t−1 gives at most c cliques per line and f through a site by greedy interval stabbing. The multiplicity of any fixed label is at most γ by disjoint shortened cores. For ℓ lines and clique cap a set g=min(γ,ℓc), w=fa. If r₀ labels per row are needed elsewhere, incidences per row on average are bounded both by (u−r₀)w and by (u−r₀)a+(t−1)g after shortening. Add u(g−1) for twice the shared-label pairs per row to twice the smaller incidence bound, giving D′. Counting pairs on the same line yields M≤ca+D′. Counting overlapping cores by left endpoints instead gives M²−(2w−1+D′)M+w(w−1)≤0 when M≥w. F takes both bounds and the trivial ℓca.
- The paper's W can be enlarged to T=⌈n/d⌉. In this implementation Z≤z since v≤T. A clique larger than z forces every owner with disjoint core to use a label in its union, or the owner would meet more than v+u disjoint label sets. Such unions therefore meet, by label disjointness and the per-line limit v. They share a point. Removing the cores through that point costs ≤fX and leaves F(B,ℓ,0), giving U. If one line has a large clique, every other line needs an external label and has clique cap min(z,Z). The alternative with Z>z is unreachable here.

For n≥14400 the simpler Lemma 10.2 suffices. Six common terms force disjoint labels for four deletions. At pitch d a label occurs at most n/(h−4) times by counting block starts. Cliques larger than ⌈n/d⌉+4 have intersecting core unions. Removing cores through their common point uses at most two cliques, or one for d>n/(2h−4). Of the remaining M owners each site lies in at most 2(⌈n/d⌉+4) cores. Counting meeting core pairs, label-core incidences and repeated labels gives M≤20(⌈n/d⌉+4)+4n/(h−4). Summing also the removed cliques gives the bound in §2.2.

### Capacities and pitch calculation

Use OK Lemmas 6.1 and 6.3. A deficient pair forms an intrinsic triple with zero. By privacy it cannot be a triple edge or be used twice. The three single-deficiency shapes up to signed dilation are {0,1,2,4}, {0,1,2,3,4,6}, {−2,0,1,2}. The first two cannot coexist at one signed scale. Counting scales gives β≤3N/4. For a deficient enclosure the row hits the enclosed interval. An AP trace on the enclosing interval gives at least two adjacent deficiencies outside Q. Otherwise the interval is absent and can be assigned uniquely. Coding actual and assigned intervals by their exterior neighbours gives (11.4). In the odd case a nearest odd site must have an incident deficiency, since otherwise hulls with it would fill the row at its spacing. This gives the extra discount on even-even pairs in §11.2. There are at least C(⌊L/2⌋+⌊B/2⌋,2) even-even pairs and at most (B+1)²/16 enclosed ones. These bounds imply V above.

At pitch d use maximum left and right arms a,b in pitch units and w=⌈Z/d⌉. In OK (11.5) the full rectangle has F slots of arm sum ≥3 with right arm ≥w. Count primitive exterior pairs by coprime rectangles, removing the three possible AP triples and the positive crossings at w except the adjacent boundary pair. A completion adds at most one new eligible pair per slot, since same-side pairs and mixed pairs below w were already covered by the extreme rows. Gcd separates the charges by pitch. Hence the positive part of F−(1−θ)D_p is sufficient, D_p denoting eligible pairs.

pitch.cpp enumerates every 3≤h=a+b≤1599 and 0≤w≤b for the nine columns (z₀,θ,K₁) in general.py, in hundredths. For each column keep w≥z₀h. Let p_h be the prefix maximum of 100 times the positive excess, p₂=0. Since h≤N/d, total excess is at most (N/100)Σ(p_h−p_{h−1})/h. The program rounds each quotient upward to millionths before checking against 100K₁.

For h≥1600, with r=max(w−1,0), t=b−r, the sieve of (11.8) gives D_p≥0.30h²−0.64rt−3h−4. Specifically, use inclusion-exclusion through 13 with ⌊a/j⌋+⌊b/j⌋ between h/j−2 and h/j, then deduct the remaining prime-square tail. Halving costs ≤1.5h in linear error. Sieve crossings through 5 at cost ≤0.64rt+1.4h. The diagonal and AP losses cost at most four. extra.py checks these constants and, for λ=1−θ, H=1−z₀(1−0.64λ), checks

    (H+2/h)²/4+λ(3/h+4/h²) ≤ 0.30λ

at 1600. The left side decreases. Since F+0.64λrt≤(Hh+2)²/4 by completing the square, there is no further excess.

### Scope of verification

The cited fixed-progression and near-star results are inputs. In particular the latter applies with the actual maximum deficit n−s, including equality at 10h=3n+2. The audit checks the use of the lemmas, derives the estimates particular to this target and recomputes the numerical bounds. It does not independently reconstruct every proof in the cited papers. The highest priorities for a second reader are the cut compression in §22.5 and the joint rooted count after (10.5). Neither the unrestricted extremal theorem nor a numerical extrapolation from the single board 820 is used.
