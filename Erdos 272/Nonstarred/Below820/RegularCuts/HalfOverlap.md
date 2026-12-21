# Equal tails and half the board in common

**Written theorem with scalar checks.** Let $F$ be a family of distinct nonempty subsets of $[n]$ with empty common intersection and every pair of distinct members meeting in a nonempty AP. Put $b=\lfloor n/4\rfloor$. For $n\ge125$, if the first and last $n-b$ sites are regular, then
$$ |F|\le D=1+\binom n2. $$
Regular means every trace there is empty or an AP. The position of the common interval matters. This does not cover an arbitrary overlap of half the board.

Use the [written cutoff](../LowerCutoff.md) from 758. For the remaining orders assume a violation. Use the setup and preliminary lemmas of [SmallerOverlap.md](SmallerOverlap.md). Both tails have length $b$, the middle $J$ has length $j=n-2b\ge2b$, and $p=n-1-\lfloor(3n+2)/10\rfloor$ bounds the pairs. No singleton occurs. The counts of genuine APs below start at size three. Use $S(n)-6$ for the ordinary intervals and $S(q)$ at each nonunit step $d$ with $2d<n$, where $q=\lceil n/d\rceil$ and $S(q)=\lfloor(q+1)^2/4\rfloor-3$. If a nonunit AP has to hit a tail, replace its price by $P_d$ from that note. Ordinary intervals hitting a tail cost at most
$$ B-6,\qquad B=b(n+1-b), $$
using the common pivot and the six forbidden long placements as there.

A crooked row meets both tails and uses at most one middle site, its label. Let $T$ count crooked triples using a label and $C$ all other crooked rows. By the crossing triple classification, if $T>n-2$ the triples have a common label or form a star centred in a tail. In the former case $C+T\le b^2+3b$ by the two high-degree vertices argument in SmallerOverlap. Use unrestricted genuine prices in that case.

## A genuine row inside the middle

In this case all crooked rows are labelled. Write $s$ for the number of their actual labels and $w$ for the width of the span, including endpoints. Use $s=w=1$ if there are none. Every internal genuine row contains all labels. Thus there are at most
$$ I(w)=\lfloor(j+2-w)^2/4\rfloor $$
internal ordinary intervals by the product of endpoint ranges, using an ordinary pivot if there are no labels.

Every row of $C$ has at least two contacts in just one tail. At a fixed step in that tail there are at most $b$ such rows by the [labelled count](Overlap.md#when-every-crooked-row-has-a-label). If only one orientation occurs then $C\le b(b-1)$. Otherwise let $x,y$ be the smallest and largest label in local coordinates $1,\ldots,j$. At step $d$ the label is one step beyond the last contact in the chosen tail, so $d\ge x$ on the left and $d\ge j+1-y$ on the right. Hence
$$ C\le b(2b-j+w-2)\le b(w-2). $$
For $T\le n-2$, if the pairs form a star of at least four edges centred in $J$, use $C+T\le b^2+b$ by the [middle-centre argument](SmallerOverlap.md#the-genuine-count-and-its-dependence-on-the-labels) and the full pair allowance. Otherwise there are at most $j$ pairs. Indeed a star centred outside $J$ forces every leaf into the internal genuine row. Use $S(n)-6+b(b-1)$ for ordinary intervals plus $C$ when $w\le b+1$. Above that width use $B-6+I(w)+b(w-2)$. Before rounding down this is convex in $w$, so it suffices to use $b+1,j$ as endpoints. Use unrestricted nonunit prices.

## No internal genuine row and at most $n-2$ crossing triples

All genuine rows must hit a tail. To improve $C$ use both orientations of the weighted count in SmallerOverlap. A row with tail lengths $l,t$ puts $1/(l+t-2)$ on each consecutive tail edge. Fix a step $d<b$ on the first side, put $q=\lceil b/d\rceil$, $f=1+[q\ge3]$. Edge groups have disjoint opposite traces. The groups larger than their minimum opposite length share a pivot in their trace unions. Rows avoiding this pivot cost at most one per edge, on at most $b-d-1$ edges. If there is no such group choose a pivot incident to an edge.

Suppose each edge has at most $p'$ owners with $t=1$, where $p'\le b$. On an incident edge each such owner costs at most one for its whole first side. Each other owner consumes at least two opposite sites and costs at most $(q-1)/q$ on this side. Summing over at most $f$ incident edges, possibly overcounting rows, gives
$$ A(p')=f\left(p'+\frac{(b-p')(q-1)}{2q}\right)+b-d-1. $$

If an edge has more than $p'\ge1$ singleton owners, its line contains the pivot. Any owner on another line at this step must hit all these distinct opposite sites. It cannot meet the first traces and a common label would force a common adjacent site on the first side. Thus $t\ge p'+1$. Moreover, two owners on the same edge of another line would share these required opposite sites, impossible. Each such edge therefore costs at most $1/(p'+1)$. A pivot line of size $Q$ costs at most $fb+Q-2$. The resulting bound is increasing in $Q\le q$, giving
$$ M(p')=fb+q-2+\frac{b-d-q+1}{p'+1},\qquad V=\min_{p'}\max(A(p'),M(p')). $$
Use the thresholds $1$ through $\min(32,b-1)$ and $\lfloor b/3\rfloor$.

At least one orientation also admits $A(q)$. Otherwise take one edge on each side with more than $q$ singleton owners. On each side select an owner whose opposite singleton avoids the other edge's entire residue line. There are at most $q$ sites on that line. These two rows miss each other on both tails. Their possible labels lie in the first and last $d$ middle sites respectively, disjoint since $j\ge2b$. This contradicts intersection. Therefore
$$ C\le\left\lfloor\sum_{d=1}^{b-1}(V+\min(V,A(q)))\right\rfloor . $$

### Singletons far from the middle

Set $r=\lfloor b/8\rfloor$. An unlabelled crooked row with only one site in a tail has a distant singleton there if that site lies outside the $r$ sites nearest $J$.

If **both** tails have such a witness, use the preceding bound on $C$ but replace $B-6$ for ordinary intervals by $B-\max(6,jr)$. For a pivot at local position $v$ in $J$, there are $r(j+1-v)$ intervals starting among the nearest $r$ left sites and ending in $J$ at or after the pivot. These miss the witness with a distant left singleton. Another $rv$ intervals to the right miss the other witness. Both losses are from the tail-reaching product. For a pivot at board site $v\le b$, the gap from $B$ to the full pivot product is at least $j(b-v)$. The intervals starting after the left witness's singleton but at or before $v$ and ending anywhere in $J$ remove at least $j\max(0,v-b+r)$ more. Reflect on the right.

Otherwise orient the count so every **unlabelled** singleton in the opposite tail uses one of the $r$ near sites. If $f=2$, charge pivot owners using the incident edge towards the middle to that edge first. The owners left for the outward edge cannot be labelled, since they stop at the pivot with another line site still available before the middle. They have at most $r$ distinct opposite singletons. When the pivot is an endpoint with just one incident edge, one full incident allowance already suffices.

The price of one incident edge with singleton cap $u$ is affine in $u$ with slope $\delta=(q+1)/(2q)$. Consequently in this orientation replace $A(p')$ by $A_r(p')=A(p')-\delta(p'-r)_+$ and $M(p')$ by $M_r(p')=M(p')-\delta(b-r)$ when $f=2$. Leave both unchanged when $f=1$. Let $V_r$ be the resulting minimum of maxima capped by $V$. The orientation admitting the separate singleton cap $q$ could be either one. Use the larger of
$$ V_r+\min(V,A(q)),\qquad V+\min(V_r,A_r(q)) $$
at each pitch and take the floor after summing. In this branch use $B-6$. The checker calls the unrefined sum with $r=b$ in the first branch.

## A large star centred in a tail

Reflect to put the centre at site $1\le c\le b$. Suppose $T>n-2$. By [the star count](SmallerOverlap.md#a-star-centred-in-a-tail),
$$ C\le b^2-1+\binom b2, $$
replacing the binomial term by $\lfloor b^2/4\rfloor$ if there is an internal genuine row. In that case also use $C\le b^2$ when $w\le b$.

**Lost endpoint choices.** Let $u\ge\lceil T/j\rceil$ be the number of right sites used in the triples and $r$ the first such site in board coordinates. Write $N=n+1$. Then $r\le N-u$. No ordinary interval starting at or before $c$ and ending at or after $r$ can occur, since it would contain a whole crooked triple. Ordinary intervals meeting a tail therefore cost at most $B-cu$.

Indeed, for an ordinary pivot $v\in J$ there are $B$ tail-reaching endpoint pairs before exclusions, by subtracting the internal product from $v(N-v)$. At least $cu$ are lost. For $v\le b$, use $v(N-v)-\min(v,c)u$, increasing up to $b$. For $N-b\le v\le r$, the stock is at most $B$ and at least $cu$ placements are lost. For $v>r$ the price is at most $(v-c)(N-v)$, decreasing from $N-b$ onwards and at most $(N-b-c)b\le B-cu$. These estimates allow short intervals. Consequently the joint price of tail-reaching ordinary intervals and triples is at most
$$ B+\lfloor T(j-c)/j\rfloor. $$
No further deduction for forbidden placements is made in this bound.

**Pitch thresholds.** Use all $j$ labels as possibilities. If a genuine row of step $d$ avoids $c$, it must cover the edges of the star on the middle and right sites. Thus
$$ T\le B_d=jb-(j-\lceil j/d\rceil)(b-\lceil b/d\rceil). $$
For the first $m=2,\ldots,8$ with $T>B_m$, steps $d\ge m$ are rooted at $c$. Use $B_m+1\le T\le B_{m-1}$ with $B_1=jb$. If none is crossed use $n-1\le T\le B_8$ and release all steps. A rooted step costs at most $a(q+1-a)-2$ for $a=\lceil c/d\rceil$, now with $q=\lceil n/d\rceil$. This is the endpoint product through the root less the singleton and at least one pair. The price increases in $c$ over this tail.

For an internal genuine row also impose $T\le sb$, and use $P_d$ for unrooted steps when $s>\lceil j/d\rceil$. Add $I(s)$ to the joint price for $w\le b$, and $I(\max(b+1,s))$ for $w>b$. In either case take the minimum with $S(n)-6+T$ before adding $C$. Without an internal genuine row use $P_d$ at every unrooted step and no internal ordinary price.

## Checks

Run `python3 -B half_overlap.py`. [The checker](half_overlap.py) uses exact fractions for the edge sums. For root positions in an interval it uses the left endpoint for the joint price and the right endpoint for rooted APs, subdividing only as needed. Every rooted price used is checked against $P_d$. The largest allowed $T$ suffices by monotonicity of the rounded joint bound. All four estimates passed at every order 125–757. The largest excesses over $D$ were $-6,-6,-32,-1$ for the common-label, no-internal small-triple, internal small-triple and star tests respectively. At order 124 the second estimate exceeds $D$ by 43. This is a limit of the calculation, not a construction.
