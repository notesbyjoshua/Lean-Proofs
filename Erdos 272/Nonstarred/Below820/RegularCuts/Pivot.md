# Long traces of crooked rows and simultaneous pivots

Let $F$ be a family of distinct nonempty sets on $[n]$ with nonempty AP intersections between distinct rows. A crooked row is a member that is not an arithmetic progression. A block is an interval of ground sites. It is regular if every row has empty or AP trace there. Write $D(n)=1+\binom n2$.

The counting lemmas below require neither nonstarredness nor a minimum order. For the numerical consequences assume in addition that the total intersection is empty and $|F|>D(n)$. Write $r$ for the second largest of the minimum omitter sizes at the $n$ sites, retaining ties.

## Consequences

* **One regular cut, anywhere.** If two regular blocks partition the board, then $r\le24$ throughout $13\le n\le819$. Equivalently, all but at most one site have an omitter of size at most 24. The bounds at smaller orders are given below. At $n=13$ one gets $r\le6$ using also the [two-site theorem](TwoSites.md).
* **Many short crooked rows.** For $45\le n\le819$, a single regular cut forces **more than $n^2/32$ crooked rows of size at most 38**. This also holds with no regularity if one counts, in addition to the short crooked rows, all larger crooked rows with a non-AP trace on at least one side of the chosen cut.
* **Arbitrary partitions.** For $45\le n\le819$ and any partition into intervals, more than $n^2/40$ crooked rows have no block on which their trace is an AP of size at least 45. If there are $p$ regular blocks, all these rows have size at most $44p$. A second comparison gives $r\le33p$, with better constants below.
* **Threshold-free estimate.** For any one regular cut and any $m\ge3$, put $K=\lceil m/2\rceil-1$. The number of crooked rows of size at least $m$ is at most $(3+1/K)n^2/K$. The proof uses a weighted version of the pivot argument. The finite comparisons use sharper pitch sums.

These are necessary conditions on a violation and bounds on subfamilies. In particular small $r$ does not force the largest minimum omitter size to be small. The conclusion for a single regular cut leaves cases even when the cut is exactly balanced.

## One pitch in a block

Fix a block $I$ of $b$ sites and put $N=n-b$. Work with any list of actual crooked rows whose traces in $I$ are APs of exact pitch $d$ and length $l\ge k\ge2$. Write $t$ for the number of exterior sites of a row. On each residue line of pitch $d$ in $I$, the traces are intervals. Call consecutive pairs on such a line edges. An edge group is **any subcollection** whose traces contain the same edge.

**Privacy.** In an edge group an exterior point used twice forces continuation of the common grid to that point in both rows. Indeed the shared edge is consecutive in both full rows, since $I$ is an interval. Thus the AP intersection has step $d$. If every exterior point of a row were repeated in the group, those continuations together with its trace would make the row genuine. Every row therefore has a private exterior point in its group. In particular the group has size at most $N$.

All repeated points in a group are on its residue line. There are at most
$$ M=\lceil N/d\rceil+1 $$
such points, by counting the two exterior pieces separately. If two edge groups have disjoint unions of traces in $I$, their sets of repeated exterior points are disjoint. A common repeated point would require the same residue and continuation to the same end of the line in $I$ in both groups. This would give a common site in their trace unions.

**Product bound.** From each group delete the rows hitting the other group's repeated exterior points. At most $M$ rows disappear from each, since the other group's repeated sites occur at most once here. Each remaining cross pair of rows meets outside $I$, and its contact point identifies both rows uniquely. Hence for group sizes $a,c$,
$$
 (a-M)_+(c-M)_+\le N.
$$
In particular no two groups of size greater than $T=M+\lfloor\sqrt N\rfloor$ have disjoint trace unions.

**Pivot.** For every group larger than $T$, take the union of its traces. This is an interval on a single line since the traces share an edge. All these intervals pairwise meet, so they lie on a common line and have a common site $v$, by taking the largest left endpoint. If there is no such group, skip the pivot term. Among rows missing $v$, every edge group now has size at most $T$. Taking arbitrary subcollections in the definition of a group is essential here.

Rows through $v$ use one of its two incident edges. If the line length is less than $2k-1$, they all use one fixed edge. In fact a trace ending at $v$ and one starting at $v$ would together require $2k-1$ sites. Thus if the group bound is $H$ and $q=\lceil b/d\rceil$, the pivot costs at most $fH$ where $f=1+[q\ge2k-1]$.

A line of $u$ sites needs just $g(u)=\lfloor(u-1)_+/(k-1)\rfloor$ marked edges to hit every trace. Mark every $(k-1)$st edge. Put $G=\sum_L g(|L|)$ over the lines of this pitch. These lengths are the quotient of $b$ by $d$, increased by one on as many lines as the remainder. This gives the general bound
$$
 U_d=\min(GN,\ fN+GT). \tag{1}
$$
Only $d\le(b-1)/(k-1)$ contribute. This extends the [last-edge product argument](RegularIntervals.md#rows-with-at-least-two-exterior-sites) to arbitrary common edges, arbitrary exterior traces and an interior block. It matters on balanced cuts because every long trace is hit without listing all its possible end positions.

## Sharpening for a single cut

Take just the crooked rows of size at least $m$ with AP or empty traces on both sides. Assign each to a side with the larger trace, choosing one side consistently in a tie. On that side $l\ge k=\lceil m/2\rceil$ and $1\le t\le l\le q$. Reflect so the assigned side is on the left.

In each residue line let $z$ be the first exterior site on its continuation, when it exists. Set aside rows that reach the last site of the line in the block and contain both $z,z+d$. Their exterior step $h$ is a proper divisor of $d$. Equality would give a genuine AP. For fixed line and $h$, two such rows would share the terminal edge in the block and $z+h$, which is off that grid. Hence the entire exceptional cost at this pitch is at most
$$
 E_d=\min(d,N,b-(k-1)d)(\tau(d)-1).
$$
Here $\tau$ counts positive divisors. There are at most $b-(k-1)d$ lines with room for a trace, and at most $N$ choices of $z$. The charge is once per **line and divisor**, regardless of the number of possible left endpoints.

For the remaining rows, the only possible repeated exterior site of any edge group is $z$. A later repeated point forces both $z$ and $z+d$ and the terminal edge. Each row pays at least $\max(1,t-1)$ private points, hence the group bound is
$$ H=\lfloor N/\max(1,m-q-1)\rfloor. $$
Take $M=1$ in the product argument. There is also no disjoint pair of groups both of size greater than $q$. Every row in the second group would have to meet the first group's unique repeated point, as it has at most $q$ exterior sites. That point cannot repeat in the second group. Thus use
$$
 T=\min(1+\lfloor\sqrt N\rfloor,q),\qquad
 B_d=\min\{GN,\ E_d+\min(GH,fH+GT)\}. \tag{2}
$$
The first alternative applies before setting any exceptions aside. Sum over pitches and add the two orientations. If $m$ is even, the side losing ties has strictly more trace sites than exterior sites on every row assigned to it. Use $k=m/2+1$ there, keeping $m$ unchanged in $H$. Take the better bound over the two possible assignments of ties. Denote the resulting bound by $B(n,b,m)$ when the left side has $b$ sites. No hypothesis on rows outside the counted list was needed.

### Weighted version and a closed bound

After setting aside the same exceptions, call a group of $h\ge2$ rows large for this test when every row in it has $t<h$. Two such groups with disjoint trace unions are impossible. Take the larger group first. Every row of the smaller one needs the first group's repeated point, giving the contradiction above. Thus these groups have a common pivot, possibly different from the pivot in (2).

Away from this pivot, at each edge sort the rows there by $t$. The $j$th value is at least $j$, including $j=1$. Otherwise the first $j$ rows would form a large group. Give each row weight $1/(l-1)$ on **each** edge of its trace. Its total weight is one. On a line segment of $u\ge k$ sites the weight at one edge, considering traces entirely in that segment, is at most
$$
 W(u)=\frac{k}{k-1}+\sum_{j=k}^{u-1}\frac1j.
$$
Indeed $l\ge\max(k,t)$ and $t\le u$, so there are at most $u$ rows at the edge. The segment costs at most $\min(g(u)u,\lfloor(u-1)W(u)\rfloor)$. Shorter segments cost zero. One may use this for all other lines and both pieces of the pivot line after removing $v$. For the uniform test use $g(u)T$ on each piece instead. In either calculation, on a pivot line of length $u$ the pivot at position $i$ costs $2H$ only if $\min(i,u+1-i)\ge k$, and at most $H$ otherwise. Maximize separately for each test, including the no-pivot alternative, before taking the smaller answer. These refinements are used in [pivot.py](pivot.py).

For a simpler bound, let $K=k-1$, $D=\lfloor(b-1)/K\rfloor$. Since at most $b$ edges occur per pitch, the total away from the pivots is at most
$$
 b\sum_{d=1}^D W(\lceil b/d\rceil)
 \le b\left(\frac{kD}{K}+\sum_{j=k}^\infty\frac{b-1}{j^2}\right)
 \le b\frac{b-1}{K}(2+1/K).
$$
The middle sum counts pitches with $jd\le b-1$ and the last step uses the integral tail. The pivots cost at most $2ND$. Each exceptional divisor also satisfies $d/h+1\le t\le q$, so there are at most $d(q-1)\le b-1$ exceptions per pitch. The cost on this side is at most
$$
 \frac{b-1}{K}\big((3+1/K)b+2N\big).
$$
Add the reflected estimate and use $b+N=n$ to obtain the stated bound. This derivation needs no search or finite range of orders.

## From long traces to short witnesses

Let $S(u,m)=\sum_{h=m}^u\min(h,u+1-h)$ and $A(n,m)=\sum_{d\le(n-1)/(m-1)}S(1+\lfloor(n-1)/d\rfloor,m)$. Genuine rows of fixed pitch are intervals meeting at a pivot on one line, so $A$ bounds those of size at least $m$.

If $r\ge m$, all rows shorter than $m$ contain a fixed pair. By [Jain's fixed-pair lemma](../../Cutoff820/AllOrders/Jain.lean#L28), at most $n-2$ of these are crooked. Here the board is $[n]$ and the subfamily through that pair inherits the AP intersection condition. The genuine short rows through a pair of gap $g$ cost at most
$$
 J(n,m,g)=\sum_{d\mid g}\sum_{h=g/d+1}^{\min(m-1,q_d)}
 \min(h-g/d,q_d+1-h),\qquad q_d=1+\lfloor(n-1)/d\rfloor.
$$
This counts feasible offsets of the pair in the AP and all possible starts on its prescribed residue line. It includes the pair itself. Thus to exclude $r\ge m$ for a regular cut it suffices that
$$
 B(n,b,m)+A(n,m)+n-2+\max_{1\le g<n}J(n,m,g)\le D(n). \tag{3}
$$

| Order | Upper bound on $r$ for any single regular cut |
|---|---:|
|13|6|
|14–16|7|
|17–21|8|
|22–28|9|
|29–35|10|
|36–50|12|
|51–80|14|
|81–125|16|
|126–200|18|
|201–300|20|
|301–500|22|
|501–819|24|

For the extra order-13 result, use $m=7$. The [two-site proof](TwoSites.md) excludes ordinary members of lengths 11, 12 and 13 in a violation, saving $3+2+1=6$ from $A(13,7)=29$. The short allowance is 32. The refined prices at side sizes 1 through 6 are $6,14,17,20,24,23$. The worst sum is $29-6+32+24=79$. This closes only the branch with $r\ge7$ and a regular cut. The same six-position saving and the refined segment prices with $m=9,10,11$ give the improvements for 17–21, 22–28 and 31–35 respectively.

To force **many** crooked rows, let $s_*=n-1-\lfloor(3n+2)/10\rfloor$. By [near-star](../../SharperNearStar.md) every site has an omitter of size at most $s_*$ in a violation. Pair members form a star or triangle, with each star leaf in any omitter of the hub. Thus all genuine rows together cost at most $A(n,3)+s_*$. Put
$$
 L(n)=D(n)-A(n,3)-s_*.
$$
The number of crooked rows outside the list priced in (2) is at least $L(n)+1-B(n,b,m)$. This is greater than $n^2/32$ at $m=39$ for $45\le n\le819$. It is also at least $n-1$ at $m=31$ for 45–80, $m=27$ for 81–300 and $m=29$ for 301–819. In a regular cut all these rows have size below $m$. If they share a centre, they require at least $\lceil(L(n)+1-B)/(n-2)\rceil$ other sites in any transversal avoiding that centre, by the same fixed-pair lemma.

For example at $n=100$ with a regular cut after 49, $L(100)=652$. Formula (2) at $m=27$ gives 420 across both orientations. At $m=39$ it gives 218. Thus at least 233 crooked rows have size at most 26, and at least 435 have size at most 38. The former separate secondary allowance of 3,699 in [the width comparison](SharedLines.md) concerns a different list and cannot simply be replaced there.

## Several cuts and separated defects

Now take **any** partition into intervals, and any $k\ge2$. Write $U(b,n-b,k)$ for the sum of (1). Count incidences of a crooked row and a block on which its trace is an AP of size at least $k$. Each block can be priced separately regardless of the other traces, so the number of such rows is at most
$$
 \sum_I U(|I|,n-|I|,k)
 \le \left\lfloor n\max_{1\le b\le n}\frac{U(b,n-b,k)}b\right\rfloor = C(n,k).
$$
In particular the same maximum works for **every partition**. At least $L(n)+1-C(n,k)$ crooked rows have no such block. This is greater than $n^2/40$ for $k=45$ on 45–819. It is at least $n-1$ with the following smaller choices.

| Order | $k$ |
|---|---:|
|45–100|22|
|101–200|25|
|201–300|28|
|301–500|31|
|501–819|34|

For a partition into $p$ regular blocks, each of those rows has size at most $p(k-1)$. They cannot share a pair by Jain, so $r\le p(k-1)$. Taking a minimum partition in [the cut argument](Cuts.md) gives $p=1+$ the maximum number of disjoint defect cut intervals.

There is a useful alternative for irregular partitions. Any one of the residual rows of size **above** $p(k-1)$ has an unequal-gap consecutive triple contained in a block where its trace has size at least $k$. Such triples are private. More generally, if all block sizes are at most $b\ge k$ and a residual row has size $a>p(k-1)$, then it has at least
$$
 \left\lceil\frac{a-p(k-1)}{b-k+1}\right\rceil
$$
distinct blocks containing such triples. Their spans are disjoint. A longest AP in the row misses at least one site of each triple since the three sites are consecutive in the row and have unequal gaps. Thus the same expression lower-bounds the row's deficit, allowing a charge in the [clipped first-contact count](../LowerCutoff.md#small-omitters-sle38). This implication is row by row. Disjoint defects spread among many owners do not imply that any one owner pays all those units.

## Verification and limits

Run in this directory with Python 3.10 or newer.

```sh
python3 -B pivot.py
python3 -B pivot_ranges.py
python3 -B pivot_many.py
```

[The cut checker](pivot_ranges.py) uses 4,887 integer rectangles for (3), 8,344 for the $n-1$ short crooked row comparisons and 9,567 for the density bound. [The partition checker](pivot_many.py) uses 5,668 for the $n-1$ comparisons and 3,073 for the density bound. Both bisect only order and block size. On a rectangle take the largest possible block and exterior sizes separately in (1) and (2), and the largest order for stock and required counts. All terms increase weakly in those inputs. For $G$, enlarging a block extends a residue line and never decreases its marked-edge count. For $J$, existing gaps and summands remain available. Use the smallest order for the target and the smallest block length in the denominator of $C$. Floors in the density checks are taken before adding the strict excess of one. No lists of candidate families or members enter these checks.

The range calculation for (3) first gives $r\le7,10,12$ on 13–16, 17–30 and 31–50. Only the further improvements at 13, 17–28 and 31–35 require the two-site theorem and the more precise segment prices. The density estimates and the later ranges use (1) and (2) alone. Jain, near-star and the prior two-site theorem are used only where specified. These are written proofs with scalar checks, outside Lean.

**Open.** The pivot bound handles long traces. The subsequent [joint bounds](Joint.md) price selected short crooked rows within the genuine AP allowance. Dispersed short contacts remain open. Neither a single common point of those rows nor the absence of a common point has been ruled out in general. In particular (3) does not imply that a single regular cut is impossible.
