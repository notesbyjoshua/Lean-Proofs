# Four sites hit twice, from order 13

**Theorem (written proof with a finite check).** Let $n\ge13$ and let $F$ consist of distinct nonempty subsets of $[n]$, with every two distinct members meeting in a nonempty arithmetic progression. For any four sites $W$,
$$
 \big|\{A\in F:|A\cap W|\ge2\}\big|\le\binom n2-1.
$$
A common intersection is allowed. Apply the proof just to the subfamily displayed, so henceforth every member hits $W$ at least twice. Write $T=\binom n2-1$. No compression or long-interval exclusion is used.

In particular, for every violation of $|F|\le\binom n2+1$ and every four sites, **at least three distinct rows** hit those sites at most once. This extends the [three-anchor calculation](../../ThreeAnchors.md) in the indicated range. For a triple member $K$ and each $x\notin K$, at least three rows miss $x$ and hit $K$ exactly once. For a pair member $K$ and any two other sites, at least three rows miss both other sites and hit $K$ exactly once.

## A common centre for pairs with at most one miss

In a violation draw an edge for each pair missed by at most one row. Two disjoint edges would leave at most two exceptional rows on their four sites. A triangle would leave at most three rows hitting its vertices at most once, since each misses an edge. If there were three, each would hit exactly one vertex, as a row hitting none uses all three misses. Add an exterior site of one of the three rows to the triangle. Such a site exists because a nonstarred family has no singleton member. At most two exceptions remain, again impossible. With fewer than three exceptions any fourth site suffices. Hence the edges, if any, share one centre $c$, without assuming compression. When there are no edges take $c$ arbitrarily.

This also controls **three-point transversals** even if they are absent as members. For $x,y\ne c$ distinct, put
$$
 Z_{xy}=\{z\notin\{x,y\}: \{x,y,z\}\text{ meets every row}\}.
$$
This is exactly the intersection of the rows missing $x,y$. At least two such rows exist, so $Z_{xy}$ is empty or an AP avoiding $x,y$. Indeed choose one such row and intersect its AP traces with every other such row. A nonempty intersection of finite APs is an AP, by intersecting their spans and simultaneous congruence classes. In particular any observed triple members through $x,y$ force their third sites' entire AP hull into **every** row omitting $x,y$. If that hull hits $x$ or $y$, then $c$ must be one of those two points.

For example, take $x\ne c$ and draw the pairs $y,z$ off $x,c$ that complete a transversal with $x$. If a vertex $y$ has neighbours on both sides, all its neighbours must lie in one residue class of step at least two missing $y$. In particular it has at most $\lceil n/2\rceil$ neighbours, with no two consecutive. There is a useful uniform bound. Put $m=n-2$ and $H=\lceil n/2\rceil$. Every vertex of degree above $H$ has all neighbours strictly to one side. Partition those vertices by direction into two sets of sizes $u,v$. Each set is independent, since two vertices adjacent to each other cannot both see their neighbours in the same direction. Summing degrees gives at most
$$
 \tfrac12\big(u(m-u)+v(m-v)+(m-u-v)H\big)
 \le mH/2+(m-H)^2/4
$$
edges by completing two squares. Thus outside one possible root there are at most $5n^2/16+O(n)$ transversal triples through the root, adding at most $n-2$ for triples also using $c$. This bounds actual triple members as well. A pair of neighbours $y-d,y+d$ alone need not force $y$, since their two-site hull has step $2d$.

## Size and pitch

Call non-AP members crooked. Assign each to one of the six pairs of $W$ it contains. Each pair gets at most $n-2$ by [Jain's lemma on a board](../../Cutoff820/AllOrders/Jain.lean#L28) with the fixed progression equal to the pair. The hypotheses hold for each assigned subfamily on the full board. At most three of the six pairs can be members, since complementary pairs are disjoint.

For pitch $d$, put $q=1+\lfloor(n-1)/d\rfloor$. AP members of this pitch are intervals on a single residue line with a common pivot. The number of size at least two is at most
$$
 S_d=\lfloor(q+1)^2/4\rfloor-1.
$$
For size at least three and $q\ge3$, it is at most $S_d-2$. At an internal pivot remove the singleton and both adjacent pairs. At an endpoint use $q-2\le S_d-2$. Shorter lines embed in a line of length $q$.

Thus it suffices that
$$
 6(n-2)+3+\sum_{2d<n}(S_d-2)\le T. \tag{1}
$$
For $N=n-1\ge127$ the sum is at most
$$
 5N^2/12+N(5+N/128)-2\lfloor N/2\rfloor .
$$
Indeed sum $N^2/(4d^2)+N/d-2$. The first six reciprocal squares plus $1/6$ are below $5/3$. For the harmonic sum, $H_{15}<10/3$, and each of the blocks 16–31 and 32–63 costs at most $1/2+1/3$ by splitting it in half. Beyond 63 each term is at most $1/64$. The left side of (1) is then at most $(5/12+1/128)N^2+10N-2$, below $N(N+1)/2$ since $(1/12-1/128)127>19/2$.

## Joint price for crooked rows and ordinary intervals

The remaining finite calculation first considers only the three positive gaps of $W$ up to reflection. A pitch must divide at least one of the six pair distances. Thus $6(n-2)+\sum S_d$ over just those pitches suffices whenever it is at most $T$. For each remaining translation, bound the nonunit AP members by summing, for $d>1$,
$$
 \min\left(S_d,
 \sum_{x<y\text{ in }W,\ d\mid y-x}
 (1+\lfloor(x-1)/d\rfloor)(1+\lfloor(n-y)/d\rfloor)\right).
$$
The factors count free extensions of the line through that pair. For the other rows use the better of $6(n-2)+S_1$ and the next bound.

Write $w_1<\cdots<w_4$ for the anchors with sentinels $w_0=0,w_5=n+1$. All ordinary members meet $[w_2,w_3]$, so their common pivot $v$ may be taken there. Assign each ordinary member and each crooked row to its **extreme** anchors $x=w_i,y=w_j$. For this class put
$$
 a=\min(x,v),\quad b=\max(y,v),\quad L=a-w_{i-1},\quad R=w_{j+1}-b.
$$
If either is nonpositive there is no interval in the class. Otherwise there are at most $LR$. If there are $u$ distinct starts and $z$ distinct ends, the union has length at least $b-a+u+z-1$.

Whenever there is such an interval, apply the run argument of [the joint bounds](Joint.md#a-common-calculation) to this union. An offending site $c$ must be outside it. If charged more than once, the pairwise intersections show that every charging step divides $|c-x|$ as well as $y-x$. Indeed on $[x,y]$ each intersection is the common grid of step the lcm, and its AP continues to $c$. Those steps form an antichain. For $m=\gcd(y-x,|c-x|)$ its size is at most $\tau(m)-\Omega(m)$, by taking one chain of $1+\Omega(m)$ divisors and counting all remaining divisors separately. Here $\tau$ counts divisors and $\Omega$ counts prime factors with multiplicity. A single charge is always allowed, even off the grid.

Let $E$ sum $\tau(m)-\Omega(m)-1$ over **all** board sites $c<x$ or $c>y$. Then the crooked count in this class is at most $n-(b-a+u+z-1)+E$. Add $uz$ and subtract $n-2$. Maximizing the resulting expression at $u=L,z=R$, and also using Jain independently, gives the excess over $n-2$ at most
$$
 \max\{0,\min(LR,(L-1)(R-1)+2-b+a+E)\}.
$$
Use zero if either range is empty. Sum over the six pairs and maximize over $v$. This and the preceding tests suffice except for placements through order 41.

## A shared catalogue for small orders

Split into the case of no pair member and the six cases of a specified pair member $P\subset W$. In the latter every owner must meet $P$. The left list consists of all genuine candidate APs $G$ satisfying the anchor and pair conditions, and a list of labels for crooked rows described below. The right list consists of all non-AP triples meeting $W$ twice or more and meeting $P$ if prescribed.

For a crooked owner $A$, choose $x<y$ consecutive in $A\cap W$, incident to $P$ if prescribed. Such a choice exists because $P\subset W$. The AP hull of a set of two or more points is the grid from minimum to maximum with step the gcd of all differences. Any AP containing the set contains this hull.

If some $c\in A$ gives $\{x,y,c\}$ with hull not contained in $A$, use this triple on the right. No other row contains it, by the intersection hypothesis. Otherwise call the owner supported for this pair. We give the label argument explicitly, following the [fixed-progression selection](../../Cutoff820/AllOrders/Selection.lean).

Let $g=y-x$. Write $B_d$ for the full grid of step $d\mid g$ between $x,y$ and $D=\{d:B_d\subseteq A\}$. This set contains $g$ and is upward closed in divisibility.

* If $D$ is not gcd-closed, choose a divisibility-maximal missing gcd $h=\gcd(d_1,d_2)$ of two members. Pick primes $p\mid d_1/h$ and $q\mid d_2/h$. They are distinct and $hpq\mid g$. Then $hp\in D$, since otherwise $d_1$ and $\operatorname{lcm}(d_2,hp)$ are members with larger missing gcd $hp$. Likewise $hq\in D$. Use the label $(x,y,h,\{p,q\})$ with mandatory set $B_{hp}\cup B_{hq}$. Two owners would share an AP containing both grids, hence $B_h$, impossible.
* Otherwise $d_0=\gcd D$ belongs to $D$. For each $c\in A$ there is a step $k\mid g$ whose grid through $x,y,c$ is filled between the extremes, by support. Such $k$ belongs to $D$. For some $c$ the step $d_0$ does not work, since otherwise $A$ itself is an AP. This $c$ is exterior to $[x,y]$, as every possible $k$ is a multiple of $d_0$. Choose the least working $k$ for that $c$. Factor $k=dp$ with $p$ prime and $d_0\mid d$. Use $(x,y,d,p,\text{side})$ with mandatory set $B_d$ and the first exterior point $x-k$ or $y+k$ on that side. Two owners with this same label share $B_d$ and the nearer of their witnessing points, since both $k$-grids reach that point. Their AP intersection fills the $d$-grid out to it, contradicting minimality for the nearer owner.

The two label types are separate. Discard a label if its mandatory base grids contain any other anchor strictly between $x,y$. Keep exterior points even if they are anchors. Distinct labels with identical mandatory sets remain separate entries.

### Matching and elimination

Every owner now uses one distinct entry. Join a left entry to each right triple contained in its mandatory set (the whole AP for genuine entries). Both ends cannot be used, by privacy of the triple. For any matching of size $k$ the price
$$
 \#\text{left}+\#\text{right}-k
$$
is an upper bound. The implementation uses augmenting paths, stopping early when sufficient. No optimal matching claim is needed.

If a genuine candidate $G$ is present, discard all genuine candidates disjoint from it and all right triples inside it. Keep $G$ itself on the left. If the resulting price is at most $T$, a violation cannot use $G$. Delete such candidates and repeat until the price passes or the lists stabilize. Each deletion is justified against the entire list still possible in a violation.

### Last cases

For the remaining cases, dropping all genuine candidates of length at least $n-k$ brings the price to at most $T$ for some $0\le k\le5$. A violation must therefore contain one of those candidates $G$. It is ordinary since $n-5>\lceil n/2\rceil$ in this range.

For each such $G$, retain genuine candidates meeting it. Every crooked row $B$ has a nonempty AP trace on $G$ and a nonempty subset of at most five exterior sites. List those single rows subject to the anchor and pair conditions. To test $B$, keep every label, retain only genuine candidates having nonempty AP intersection with $B$, and omit all right triples inside $B$. Add one to this price to pay separately for $B$. This safely bounds the family since no other row can use a private triple inside $B$. Discard $B$ if this bound is at most $T$.

Finally group the remaining individual rows, genuine and crooked together. Place each in the first class in which its intersection with each earlier row is empty or not an AP, starting a new class if necessary. A family can take at most one per class. The check needs no search through families.

## Replay

[The checker](four_sites.cpp) uses zero-based coordinates. The order loop includes 13–127. For three anchor gaps $a,b,c$ it uses $a\le c$ by reflection and all possible translations, with harmless duplicates when $a=c$. The catalogue and residual stages fail closed above their respective size limits. From this directory run

```sh
g++-15 -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fsanitize-undefined-trap-on-error four_sites.cpp -o /tmp/erdos272-four-sites
/tmp/erdos272-four-sites
```

The checked run passed 22,592 placements reaching the catalogue. Each placement has seven pair cases. Of those cases, 244 required the final interval argument. The last columns are maxima over those residual cases and their forced intervals.

| $n$ | Residual cases | Exterior sites | Surviving rows | Classes | $T$ |
|---:|---:|---:|---:|---:|---:|
|13|110|5|345|70|77|
|14|60|5|372|83|90|
|15|40|4|313|93|104|
|16|24|3|122|95|119|
|17|3|2|118|107|135|
|18|4|3|145|120|152|
|19|1|3|129|121|170|
|20|2|3|148|139|189|

This theorem alone does not force four sites meeting almost every row twice. That implication is still missing for a general violation.
