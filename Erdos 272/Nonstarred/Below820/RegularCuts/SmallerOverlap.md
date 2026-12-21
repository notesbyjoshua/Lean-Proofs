# Smaller overlaps by counting triples and intervals together

Let $F$ be a nonstarred family of distinct nonempty subsets of $[n]$ with all intersections of distinct members nonempty APs. Put $D=1+\binom n2$. An interval is regular if every member has empty or AP trace there.

**Theorem.** For $n\ge13$, a regular prefix and a regular suffix with at least $\lceil2n/3\rceil$ common sites imply $|F|\le D$.

There is an additional conclusion for ends of comparable size. If both the first $n-t$ sites and the last $n-t$ sites are regular, the following $t$ suffice. The same conclusion holds if the actual prefixes or suffixes are longer.

| Order | Allowed $t$ |
|---|---:|
|38–43|$\lfloor n/5\rfloor$|
|44–78|$\lfloor21n/100\rfloor$|
|79 and above|$\lfloor11n/50\rfloor$|

For instance order 100 allows two intervals of length 78 overlapping in 56 sites. The earlier [overlap theorem](Overlap.md) required 75 common sites for its general conclusion. Its quantitative deletion estimates are separate. The zero-overlap case has a [different necessary condition](SplitCharge.md).

## Setup

Assume a violation. Use the [written cutoff](../LowerCutoff.md) for $n\ge758$. Write $L,J,R$ for the left tail, common interval and right tail in order, of sizes $a,j,b$ with $a\le b$ by reflection. A tail of size at most two is excluded by [the two-site theorem](TwoSites.md). For the general result shrink the tested intervals until $a+b=\lfloor n/3\rfloor$. A restriction to a smaller interval preserves regularity. Through order 17 one tail necessarily has size at most two. For the other ranges simply take the indicated equal tails. In every remaining test $n\ge18$, $3\le a\le b$ and $j\ge2b$.

As in [Overlap.md](Overlap.md#reduction-and-inheritance), singletons are impossible, the [near-star bound](../../SharperNearStar.md) allows at most $p=n-1-\lfloor(3n+2)/10\rfloor$ pair members, and the six ordinary intervals of length at least $n-2$ are forbidden. All crooked (non-AP) rows hit both tails and have at most one middle site, called their label if present. Write $T$ for the number of crooked triples with a label, $C$ for all other crooked rows. All AP counts below start at size three.

### Stronger counts for the crooked rows

Any two rows counted here sharing a pair in one tail cannot share even a single point in the opposite tail. The common AP would have step at most $b-1$ and pass through at least two middle sites. This works even if the pair is not consecutive. Consequently at most $b$ crooked rows contain any given pair within a tail.

**Weighted count.** In the notation of [the earlier pivot proof](Overlap.md#private-points-and-a-pivot-in-each-pitch), use both orientations. For a row of $C$ with tail lengths $l,t$, place $1/(l+t-2)$ on each consecutive edge of both traces. These weights sum to one. On a tail of size $u$ with opposite size $v$, fix the pitch $d$. Edge groups with more rows than the minimum opposite length have intersecting trace unions by the same private-site argument, which did not require $l\ge t$. Explicitly, if two unions were disjoint, equal labels across the groups would be impossible since the preceding site at distance $d$ would be common. A minimum-length opposite trace in the smaller group cannot meet all the disjoint opposite traces of the larger group.

Thus these unions have a common pivot in a residue line. In the absence of any such group choose a site on an edge. Rows through it cost at most $v$ per incident edge in this orientation. Each has side weight at most one. Off the pivot, if $h$ rows use an edge, each has $t\ge h$ so its total edge weight is at most one since $l\ge2$. There are at most $u-d-1$ remaining edges. Summing gives
$$
 C\le F_0=W(a,b)+W(b,a),\qquad
 W(u,v)=(u-1+\lfloor(u-1)/2\rfloor)v+\binom{u-1}2 .
$$

**Internal genuine row.** If a genuine row lies wholly in $J$, every crooked row has a label. For a fixed label the nearest left and right contacts determine the row uniquely. Indeed the three consecutive sites have unequal gaps, since equal gaps would glue the two traces to an AP. Any other row containing the three would have a non-AP intersection. Thus at most $ab$ crooked rows use one label.

As in [the labelled count](Overlap.md#when-every-crooked-row-has-a-label), no crooked row can use two or more sites on both sides. The price for rows with at least two in the tail of size $u$ is
$$
 M(u,v)=\sum_{d=1}^{u-1}\max(v,\min(d,u-d)).
$$
If both types occur use $F_1=M(a,b)+M(b,a)$, otherwise the larger summand suffices. In the former case the span of the labels, counting both endpoints, is at least $j-a-b+4$. The left type uses one of the first $a-1$ middle sites and the right type one of the last $b-1$.

**Many triples at one middle site.** The [crossing triple classification](Overlap.md#crossing-triples) gives three possibilities. They are a star centred in a tail, at most $s+a+b-2$ triples if there are at most $s$ labels and at least two triple labels, or triples at just one label. In the last case if $T>a+b$, the bipartite graph of the two tail contacts has two vertices of degree at least two in the left tail. Otherwise it has at most $b+a-1$ edges. A crooked row missing the label covers this graph. It contains both vertices or, on missing either, contains two specified neighbours of that vertex. Each of these three pair conditions costs at most $b$. Including rows using the label gives $C+T\le ab+3b$.

### The genuine count and its dependence on the labels

For each $d$ with $2d<n$ put $q=1+\lfloor(n-1)/d\rfloor$, $S(q)=\lfloor(q+1)^2/4\rfloor-3$. At a given pitch the genuine intervals have a common pivot on one residue line. Use $S(q)$ unless the AP must meet a tail, in which case use
$$
 P_d=\min(S(q),u(q+1-u)),\qquad
 u=\min(\lfloor(q+1)/2\rfloor,\lceil b/d\rceil)
$$
by [the affine pivot bound](Overlap.md#the-joint-ap-price).

* If there is **no internal genuine row**, use $P_d$ for $d\ge2$ and $b(n+1-b)-6$ for ordinary intervals. For an internal pivot between sites 3 and $n-2$ all six forbidden long placements meet a tail. Within two sites of an end even $2(n-1)\le b(n+1-b)-6$ for these parameters.
* Otherwise define a required set in $J$ starting with every crooked label. If at least four pairs occur they form a star. If its centre lies in $J$, all crooked rows using the centre cost at most $ab$. Any others contain the four leaves, including at most one middle site, so share a pair within a tail if any such row exists. This gives $C+T\le ab+b$ and the pair allowance $p$. If its centre lies outside $J$, every internal genuine row contains **all leaves**, so include them in the required set. Outside the special middle-centre case the pair allowance is at most $\min(p,\max(3,s))$ where $s$ is the size of the required set. If it is empty use $s=1$ with width one and no required location. This only occurs with no crooked rows, and imposes no restriction on an internal AP.

Let $w$ be the size of the interval spanned by the required set. Every internal genuine row contains this set. The [ordinary loss formula](Overlap.md#the-joint-ap-price) applies with $w$ in place of the number of labels, since it counts possible endpoint choices around their span. In particular use
$$
 I(w)=S(n)-\max\left(6,\left\lfloor
 \frac{(\lfloor\sqrt{(j+1)^2-(j+2-w)^2}\rfloor-(b-a))_+^2}{4}
 \right\rfloor\right).
$$
The six forbidden long intervals are disjoint from the internal placements, as both tails have size at least three.

When $w<2s-1$, all nonunit progressions must reach a tail. When $w\ge2s-1$, use that lower bound on the span and apply $P_d$ whenever $s>1+\lfloor(j-1)/d\rfloor$, using $S(q)$ otherwise. This split prevents a large nonunit count from being combined with the ordinary stock of a tightly clustered set. For the two-sided multi-site case also apply $w\ge j-a-b+4$ to the ordinary loss.

### A star centred in a tail

Reflect so the centre $c$ is in the left tail of size $h$, with opposite size $k$. The pairs $(x,r)$ for triples $\{c,x,r\}$ use $x\in J,r\in R$. There are at most $sk$ possibilities, with $s=j$ as a safe upper bound when there is no internal genuine row. If $T\le n-2$ this bound and $n-2$ suffice for pricing the triples separately.

Suppose $T>n-2$. As in [the earlier star argument](Overlap.md#crossing-triples), two opposite vertices each have multiple labels. All crooked rows missing $c$ contain both, so their nonempty left traces are disjoint and they cost at most $h-1$. Through $c$, the rows with another left site cost at most $(h-1)k$ by fixing that site and an opposite contact. Those in $C$ with only $c$ there cost at most $\binom k2$ by privacy of a right edge. When every crooked row is labelled, this last cost is at most $\sum_{d<k}\min(d,k-d)=\lfloor k^2/4\rfloor$, since the left singleton is fixed and there is only one row per step and label. Cap $C$ by the sum of these three prices and independently by the applicable $F_i$.

**Charging triples to intervals.** In the $jk$ cells of left endpoints in $J$ and right endpoints in $R$, use local coordinates $1\le x\le j$, $1\le r\le k$. A triple at $(x,r)$ with $x<j,r>1$ excludes the interval from middle site $x+1$ to right site $r-1$, since that interval would miss the triple. These exclusions are distinct, including when the interval would already be too short. At most $j+k-1$ triples are outside this injection. Thus the ordinary count plus $T$ is at most
$$
 jk+j+k+h(n+1-h)-6+
 \begin{cases}
 \lfloor(j+2-w)^2/4\rfloor&\text{if there is an internal genuine row},\\
 \lfloor(k+1)^2/4\rfloor&\text{otherwise}.
 \end{cases}
$$
Indeed intervals starting in the left tail contribute at most $h(n+1-h)-6$ by the pivot argument and the forbidden long placements. Intervals wholly on the right are impossible with an internal row. Without one, all internal intervals are absent. Take the better of this joint count and the separate ordinary and triple bounds.

**Pitch thresholds.** Set $w=j$ when there is no internal genuine row. A genuine row of step $d$ avoiding $c$ must cover the triple edges. It touches at most $u_d=\min(s,1+\lfloor(w-1)/d\rfloor)$ possible labels and $v_d=\lceil k/d\rceil$ opposite sites. Hence
$$
 T\le B_d=sk-(s-u_d)(k-v_d).
$$
The thresholds decrease weakly. For the first $m$ between 2 and 8 with $T>B_m$, all pitches $d\ge m$ are rooted at $c$. Cap their individual counts by $r(q+1-r)-2$ with $r=\min(\lceil h/d\rceil,\lfloor(q+1)/2\rfloor)$. This counts intervals through the root, removing its singleton and at least one pair on a line supporting a size-three row. Use $sk$ for $m=2$, and $B_{m-1}$ for $m>2$, as an upper bound on $T$. If none is crossed use $B_8$ and unrestricted pitches. No threshold crossing is assumed.

## Verification

Run `python3 -B smaller_overlap.py`. The [integer checker](smaller_overlap.py) uses [the earlier formulas](overlap.py) for $S,M,I$. With no internal row, the non-star cases other than the large middle-centre case have $T\le n-2$. With an internal row, for the ordinary small-triple cases it adds $\max(s+a+b-2,a+b,\min(n-2,sb))$ to the appropriate multi-site price and caps their sum by $abs$. The separate star and middle-centre tests are upper bounds even when some of the counted cases are infeasible.

The checker bisects ranges of $s$, using the lower endpoint for span lower bounds and nonunit losses, and the upper endpoint for the pair allowance, triple capacities and span upper bounds. These roundings are outward since $B_d=sv_d+u_d(k-v_d)$ increases in $s,w$. The two span ranges cover $s=1$ via the wide case and all $s>(j+1)/2$ via the narrow case. The root thresholds use the upper bounds for $B_{m-1}$ without testing whether $T>B_m$ is feasible.

There are 46,004 general order and tail comparisons, then one equal-tail comparison per order from 38 to 757. No row lists enter these comparisons. The inherited dependencies on the earlier two-site result and the written cutoff remain. The overlap hypothesis does not follow from regularity on two disjoint blocks.

For orders from 125, [the equal-tail refinement](HalfOverlap.md) allows $t=\lfloor n/4\rfloor$.
