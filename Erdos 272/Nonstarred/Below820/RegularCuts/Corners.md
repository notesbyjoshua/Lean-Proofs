# Missing ordinary intervals across a cut

**Written result with scalar checks.** Let $n\ge13$ and let $F$ be a family of distinct nonempty subsets of $[n]$ with empty common intersection, every two distinct members meeting in a nonempty AP. Suppose $|F|>1+\binom n2$. For **every** cut into two nonempty intervals, more than the indicated number of crooked rows (non-AP members) must have either a nonempty non-AP trace or a trace of size at most $k-1$ on at least one side.

| $k$ | Threshold on the smaller trace | Number strictly above |
|---:|---:|---:|
|4|3|$n^2/500$|
|5|4|$n^2/100$|

On a regular cut every trace is empty or an AP. Thus for such a cut the lists consist entirely of rows with few contacts on one side. In particular, a violation at order 700 with a regular cut after 350 would require at least 981 crooked rows with at most three contacts on one side, and at least 4,901 with at most four. The first list is included in the second.

We prove a stronger count for the complementary list by coupling it to the ordinary intervals. Fix $k\ge3$. Write $C$ for the number of crooked rows with **both** traces APs of size at least $k$. All subsequent counts of crooked rows until the final comparison refer only to this list. The argument needs no regularity of the remaining rows.

## A restriction at the two endpoints

Write $a,b$ for the sizes of the left and right blocks. An ordinary member $[1+x,n-y]$ with $0\le x<a$ and $0\le y<b$ must omit all but at most one site from one of the two traces of each counted row. Indeed, if at least two sites survive on each side, the AP intersection has the same step as each original trace, since it contains consecutive sites of each. The last left and first right sites both survive, so their gap is also that step. This would make the entire row genuine.

Measure positions from the outer end of each block inwards. Let $F_{a,b}(x)$ bound the number of counted rows with penultimate site on the left at most $x$. Use $F_{b,a}(y)$ on the right. The necessary condition for that ordinary member is
$$ C\le F_{a,b}(x)+F_{b,a}(y). \tag{1} $$
In particular $C\le\min(F_{a,b}(a-1),F_{b,a}(b-1))$ even if there are no ordinary members.

Ordinary members of size at least three are intersecting intervals and have a common pivot. For a pivot $v$ in the left block define
$$
 L_{a,b}(v,C)=\left\lfloor(n+1)^2/4\right\rfloor-v(n+1-v)-3
 +\sum_{x=0}^{v-1}\#\{0\le y<b:F_{a,b}(x)+F_{b,a}(y)<C\}.
$$
These forbidden endpoint pairs all cover the pivot. We start with the full pivot product, even allowing lengths one and two. The subtraction of three converts the resulting loss to one relative to the usual size-at-least-three stock $S(n)=\lfloor(n+1)^2/4\rfloor-3$. Reflect for pivots in the other block. Thus the ordinary loss is at least
$$
 L(C)=\max\{6,\min(\min_{1\le v\le a}L_{a,b}(v,C),\min_{1\le v\le b}L_{b,a}(v,C))\}.
$$
The six forbidden placements come from [TwoSites.md](TwoSites.md), as in [SplitCharge.md](SplitCharge.md#pair-members-and-the-final-inequality). They are not added to the missing endpoint pairs. With no ordinary members we can use any pivot. This bound is nondecreasing in $C$.

## The penultimate site bound

In either orientation let $b$ be the block under consideration and $N$ the opposite size. Assume both are at least $k$. Use the edge groups, exception count $E_d$ and pivot of [SplitCharge.md](SplitCharge.md#repeated-points-on-the-opposite-side). To recall, for a given step $d$ in the first block, at most
$$ E_d=\sum_{1<e<d,\ e\mid d}\left\lceil\min(N,d,b-(k-1)d)/e\right\rceil $$
exceptions need removal. Within any group sharing an edge only one opposite site can then repeat, the next site $z$ of this residue line across the cut. Groups on different lines cannot have the same repeated point. Every group of $h$ rows consumes at least $1+\sum(t_i-1)$ opposite sites for their opposite lengths $t_i$, giving $H=\lfloor(N-1)/(k-1)\rfloor$ as a group bound. Groups containing two or more rows of opposite length below $h$ have a common pivot in their first-trace unions. Thus in any group avoiding the pivot all but at most one row have $t_i\ge h$. This implies $(h-1)^2+k-1\le N$, so use
$$ Z=\min(H,1+\lfloor\sqrt{N-k+1}\rfloor) $$
away from the pivot.

To bound $F_{b,N}(m)$ restrict to $(k-1)d<b$ and $(k-2)d<m$ and a board of size $s=\min(b,m+d)$ on this side. Indeed the penultimate site is at least $1+(k-2)d$ and the last is at most $m+d$. If $s+d\le b$, no trace reaches its terminal site on the full line. In this case opposite traces in an edge group are disjoint without any deletions. Use $E_d=0$, $H=\lfloor N/k\rfloor$, $Z=\min(H,\lfloor\sqrt N\rfloor)$. For the last bound, groups with even one opposite length below their size have pairwise intersecting first-trace unions by testing the shorter opposite trace in the smaller group against the disjoint traces of the larger. Away from their common pivot a group of size $h$ consumes at least $h^2$ sites.

Mark every $(k-1)$st edge starting at the beginning of each line in the restricted board. Every first trace hits one. Let $G$ be the sum of $\lfloor(q-1)/(k-1)\rfloor$ over line lengths $q$. Rows through a pivot use at most two incident groups, and one group suffices if $s\le(2k-2)d$. Indeed traces using only the left and only the right incident edge would together require at least $2k-1$ sites on that line. Use
$$ F_{b,N}(m)=\sum_d\left(E_d+\min(HG,ZG+H(1+[s>(2k-2)d]))\right). $$
Every larger $m$ also yields a valid upper bound, so take suffix minima to ensure monotonicity.

## A second bound on $C$ using unequal weights

We need an independent bound for large $C$. On the first block choose a positive weight $A$ and on the other a weight $B$, exchanging them in the reflected count. A row of lengths $l,t$ gives each consecutive first edge weight
$$ w(l,t)=\frac{Al}{Al(l-1)+Bt(t-1)}. $$
Its two sides together pay exactly one. Write
$$ M(t,q)=\max_{k\le l\le q}w(l,t),\qquad
 W(q)=\frac{Aq(q-1)}{Aq(q-1)+Bk(k-1)} $$
with both zero for $q<k$. These bound the price per edge and the total first-side share respectively, using $t\ge k$ for the latter. Let $Q=757$ be a uniform upper bound on trace lengths in the checked range. With a group size cap $h$ the off-pivot price per edge is at most
$$ R(h)=\max_{1\le i\le h}\big(M(k,Q)+(i-1)M(\max(k,i),Q)\big) $$
by the all-but-one property and monotonicity in $t$.

At a fixed pitch $d$ consider only lines with at least $k$ sites. For any collection of entire such lines with $e$ edges in total, charge $eR(h)$ and add the largest positive correction among its lines. On a line of length $q$ the correction is the maximum over pivot positions $i$ of
$$
 S_h(i-1)+S_h(q-i)+h\max(W(q),W(i)+W(q+1-i))-S_h(q),
$$
where $S_h(u)=(u-1)R(h)$ for $u\ge k$ and zero otherwise. This is the [two incident edges argument](SplitCharge.md#pivot-and-the-weight-at-an-edge). It applies separately to any restricted list with group bound $h$. Take the minimum with $ehM(k,Q)$. Call the result the price with cap $h$. The full collection initially has cap $H$ after exceptions.

**A large group on one line.** Fix any integer $k\le p<H$. Either the full collection has cap $p$, or one line contains an edge with more than $p$ owners. In the latter case price that line alone with cap $H$. On any other line all first traces miss those owners on the first side. Thus they must meet all their opposite traces. Except for rows using the heavy group's repeated site, this requires at least $p+1$ opposite sites. In an edge group on the other line at most one row can use that repeated site. The other rows number at most $\lfloor(N-1)/p\rfloor$ by the opposite-site count. This also works when the heavy group has no repeated site. The price per edge on every other line is therefore at most
$$ M(k,q_*)+\lfloor(N-1)/p\rfloor M(p+1,q_*),\qquad q_*=\lceil b/d\rceil. $$
Maximize over the possible distinguished line lengths and the alternative with cap $p$. Minimize over tested $p$ and the original full price with cap $H$. Finally add $E_d W(q_*)$ once. The floor of the sum over pitches and orientations bounds $C$.

## Comparison and scope

With the pair bound $p_*=n-1-\lfloor(3n+2)/10\rfloor$ from [near-star](../../SharperNearStar.md), no singleton and the usual [genuine AP bound](FourSites.md#size-and-pitch), the remaining crooked count is at least
$$
 \binom n2+2-p_*-\sum_{2d<n}S(\lceil n/d\rceil)+L(C)-C.
$$
If either side has fewer than $k$ sites take $C=0$. Otherwise both independent bounds apply. For each interval of possible values of $C$, use its lower endpoint for $L(C)$ and upper endpoint for the subtraction. [The checker](corners.cpp) shrinks such intervals until the target passes or a single value remains. It tests every order 13–757 and every cut up to reflection, using the [written cutoff](../LowerCutoff.md) thereafter.

For $k=4$ the shorter side has weight 3 when its size is at most $21n/50$, otherwise 1. All other weights are 1. The trial thresholds $p$ stop at $3\lfloor\sqrt N\rfloor$. The choices only affect strength. The checker rounds $M,W$ upwards in millionths. The correction subtracts the identical rounded baseline included for its line. Only integer parameters, lengths and endpoint counts are used. There are 143,226 comparisons for each $k$.

Run from this folder with a C++17 compiler.

```sh
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all corners.cpp -o /tmp/erdos272-corners
/tmp/erdos272-corners
```

The method still permits many crooked rows with one to three sites in a block. The missing-interval test needs at least two surviving sites in each block. In particular it gives no penalty for a crooked row using only one site on the left, regardless of its right trace.
