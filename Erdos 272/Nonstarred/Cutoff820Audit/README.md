# Nonstarred Erdős 272: proof route to the cutoff 820

Status: new scalar certificate. The full mathematical conclusion imports
O'Keefe, *A sharp bound for families with arithmetic progression
intersections*, v1 (14 December 2026), and the earlier concentrated and
two-point-transversal refinements. It has not been independently formalized
or audited end to end. No claim of priority relative to other preprints is made.

## Notation and dependencies

A legal family consists of distinct subsets of [n] with nonempty AP
intersections between distinct rows. D(n)=binom(n,2)+1. A counterexample is
nonstarred and has >D(n) rows. N=n-1. Use the earlier concentrated theorem
(n>=300: no counterexample has two pair members through a point or more than
N pair/triple members through a point), and the preceding two-point-
transversal exclusion (n>=300). Consequently a counterexample has no
singleton or pair member, and at most N triples through any one site.
These are mathematical dependencies, not results verified by this new script.

H_k is the intersection of rows of size <=k, with intersection of an empty
collection equal to the board. Let r be the first threshold with |H_r|<=1
and s the first with H_s empty. The smallest row has size m<=r<=s.
Let H be the subfamily consisting of rows of size >=4.

## Large omitter reduction (all n>=820)

If s>=27 sqrt(n)/20 then a site h in H_(s-1) has shortest omitter of size s.
Every triple contains h, so there are <=N triples, and deleting them still
leaves a shortest omitter of h of size s. Apply O'Keefe section 10.2 to H.
For t<=n, its one-dimensional convex bound, even including the 5/(4n)
comparison allowance used there, is <.497 using the exact endpoints in
prelim(). For t>=n apply the same box maxima from that section. In (10.4),
(10.5), the combined rounding allowance is
[log((2n+1)/9)+1/3+9/4]/n: the terms other than nonunit rounding have total
coefficient 2(1-alpha)+alpha+alpha+1/4=9/4.
This expression is decreasing for n>=820 and <8/820 there. Thus the two
displayed bounds for sigma<=1/16 and sigma>=1/16 are both <.497.
Since .497*n^2 < D(n)-N for n>=820, restoring at most N triples cannot
produce a counterexample. Hence s<27 sqrt(n)/20.

This imports the continuous inequalities and box comparison of section
10.2. The script only checks the final rational comparisons.

## Restricting the short rows (820--999)

Let G_r be the maximum genuine stock at lengths >=r plus a bound on the
genuine rows of length <r. These shorter rows contain a common pair
at gap g. For each divisor t of g which can be the number of steps between
the pair, sum (j-t) over 3<=j<r, j>t. This equals
binom(r-t,2)-[t=1] for t<=r-2. Maximize over g. Thus G_r is G(n,r).
The crooked count is bounded by V0(s)+sum_{i=1}^{r-1} Vi(r-1), using Lemma
5.1 with a minimum row and padding its contact slots to r. Here
Vi(t)=t(n-i-2)-binom(t,2). This excludes small r.

If at least two triples exist, they share a common pair K since r>3.
Every K-omitter contains all distinct triple labels (at least two). If
there are two or more such omitters, all contain the AP hull of the labels.
Lemma 4.3 on the n-2 allowed sites gives at most n-4 crooked omitters.
The same upper bound covers at most one omitter. Crooked rows meeting K
are bounded by V0(s)+V1(r) (as in section 19.4(ii)): choose h in H_(s-1)
and first contact h; for the other point of K use its omitter of size <=r
if r<s, and an omitter of size <=s=r otherwise. The finite comparison
G_r+V0(s)+V1(r)+n-4<=D(n) excludes this case. Hence there is <=1 triple
and |H|>=D(n) under a counterexample. The remaining grouped test actually
proves |H|<=binom(n,2)-1, stronger than needed.

## New joint charge inequality

Use the original witnesses defining r,s even after removing the sole
possible triple. For H write P for the ordinary count, G' for the nonunit
genuine count and C for the crooked count. At P>=p,
- G' <= G_r-S(n,r); this retains ALL short genuine stock in this upper
  bound, and so is independently valid, rather than subtracting a lower
  bound for P.
- P <= min(S(n,4), S(n,r)+binom(r-1,2)).
- W_j := sum of min(j, deletion distance) over crooked rows is bounded
  by W(n,r,r,s,j), via Lemma 5.1 and (4.7) with padded slots.
- The number of available intrinsic non-AP triples is at most T(n,p)
  by (10.1), with u=max(0,floor(sqrt(4p))-1).

For a size threshold k, write a_j(k) for the minimum lower price in
Proposition 7.1 over sizes >=k, clipped deletion distance j. For j outside
the possible columns of a given size the code pads by the last entry,
which only weakens the bound (the corresponding size/distance is
impossible). The uniform tail entry for size >=31 is included.

L(n,k,i,p0) is an upper bound on the number of crooked rows at minimum
size k with at most i deletions, given at least p0 ordinary members at
that minimum size. The code uses only section 22.5's first-kind
common-block cliques (t=t1, e=0) with i=1 in that section's *divisor
parameter* (distinct from the deletion bound i here), long-interval
union constraints, cut constraints for the row count, and the
F,U and line-count bounds. It does not use edge cliques, enhanced
label counts, or Section 22.8's certificates. If the minimum-size
hypothesis k>=2i+2 is absent it uses an intentionally vacuous bound.

Two simultaneous estimates:

1. All crooked rows below r contain a pair, hence at most n are short.
   There are at least (p-binom(r-1,2))_+ ordinary rows of size >=r.
   Denote corresponding few-deletion bounds by L_i. For j=1,...,5,
      j C <= W_j + (j-1)n + sum_{i<j} L_i,
      a_j(r)(C-n) <= T + sum_{i<j}(a_(i+1)(r)-a_i(r)) L_i.
   Also C<=W_1. These are the deletion and intrinsic triple counts.

2. NEW: split crooked rows by containment of h in H_(s-1).
   Rooted count X<=V0(s). Each omitter has size >=s.
   At least (p-S(n,4)+S(n,s))_+ ordinary rows have size >=s.
   Apply section 22.5 to the whole size>=s subfamily, which in particular
   bounds its crooked omitters with at most i deletions by L'_i.
   Then
      j C <= W_j + (j-1)V0(s) + sum_{i<j} L'_i,
      a_j(s)(C-V0(s)) <= T + sum_{i<j}(a_(i+1)(s)-a_i(s)) L'_i.
   The first follows by charging each rooted row at least one and
   each omitter min(j,delta); the second uses only omitter intrinsic
   triples. No disjointness between these two estimates is assumed:
   take their minimum.

All expressions use integer upper bounds. In the program a computed
bound on C may replace a larger L_i or L'_i; each counts a subfamily of
the crooked rows. The inequalities are applied sequentially, so this
does not create a circular argument.

For each group of five board orders [l,n], embed on the largest board.
The original thresholds r,s are unchanged. Use m=r as an upper bound,
which weakens the first-contact charge. Enumerate every 4<=r<=s<=
floor(sqrt((729*n-1)/400)); no additional narrowed threshold ranges
are required. The target is binom(l,2)-1. As P>=p, if the resulting
crooked bound is c, all ordinary counts through
p'=min(Pmax,binom(l,2)-1-Gprime-c) pass. Resume at p'+1. Counts below
max(0,binom(l,2)-Gprime-W1) are already impossible for H>=binom(l,2).
The calculation rejects if an interval cannot advance.

## Orders >=1000

By Proposition 10.1, |H|<=B(n)-N, where
B(n)=D(n)+floor(N/4). If the number of triples is <=N-floor(N/4),
this immediately implies |F|<=D(n).

Otherwise, with s<27 sqrt(n)/20, use the following exhaustive cases.
If the triples have empty intersection, each of the three sites of
a fixed triple has a triple omitting it. First-contact counting gives
at most 9(n-2) crooked rows.
If the common intersection is a single point h, all omitters of h
must meet either two disjoint links of the triple graph or all three
edges of a link triangle. This gives <=4(n-3) crooked omitters through
at most four contact pairs, and <=V0(s) crooked rows containing h.
If the common intersection is a pair, repeat the pair argument above,
now with at least N-floor(N/4)+1 labels. The bound is
V0(s)+V1(s)+max(1,n-2-(N-floor(N/4)+1)). A sole triple is in the easy
small-count case.

Add the unrestricted genuine stock of length >=3, using its exact
value from 1000--1179, or (14.3) above. For n>=1180 all three crooked
bounds are <=(27/10)n^(3/2)+n, and the normalized total is at most
329/800+(27/10)/sqrt(n)+(2+log(n/2))/n. Its excess above
(n-1)/(2n) is negative at n=1180 by the rational check, and decreases
thereafter (equivalently the displayed upper bound decreases while
the target increases). This closes the infinite tail.

Construction: all pairs and triples containing a fixed point plus
its complement give D(n), for n>=3.

## Reproduction

Run `python verify_820.py --jobs 4` without -O (assertions enabled).
The earlier two-point and concentrated certificates are separate
mathematical dependencies. This archive verifies the new scalar
bridge and records the exact group counts, not a Lean proof.
