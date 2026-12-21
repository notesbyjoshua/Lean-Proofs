# Paying for crooked rows from the ordinary interval count

Let $F$ be a family of distinct nonempty subsets of $[n]$ whose pairwise intersections are nonempty arithmetic progressions (APs). Write $N=n+1$, $n\ge13$, and $Q=\lfloor N^2/4\rfloor-3$. Let $I$ count genuine ordinary intervals of size at least three. A crooked row is a member that is not an AP. The following bounds apply to crooked rows of **any** length, with no regularity assumption.

## Two joint bounds

1. Select at most $\lfloor 4n/25\rfloor$ pairs in $[2N/5,3N/5]$. Let $C$ count crooked rows in which some selected pair occurs **consecutively in the row**. Then $I+C\le Q$.
2. Select at most $\lfloor n/12\rfloor$ pairs in $[N/3,2N/3]$. For a gap $g$ let $w(g)$ be the maximum size of a set of divisors of $g$ pairwise incomparable under divisibility. If the sum of these widths over the selected pairs is at most $N/4$, then $I+C\le Q$ even when $C$ counts every crooked row **containing** a selected pair. For example the width condition holds if every selected gap has width at most three.

Here $Q$ is just the usual allowance for the intervals alone. Both statements allow the pairs to be chosen after seeing the family. Adding the other pitch bounds and the actual number of pair members gives
$$
 \#\{\text{genuine AP rows of size at least two}\}+C
 \le A(n,3)+\#\{\text{pair members}\},
$$
with $A$ as in [the pivot argument](Pivot.md#from-long-traces-to-short-witnesses). There is no cost for these crooked rows beyond the usual AP bound.

### A common calculation

Put $J=[a,N-a]$ with integer endpoints and length at least three. Suppose the selected pairs lie in $J$. Charge each counted crooked row to one eligible pair. With $h$ selected pairs, a first bound is $C\le B=h(n-2)$ by [Jain's fixed-pair lemma](../../Cutoff820/AllOrders/Jain.lean#L28). For consecutive pairs this follows directly by the private point argument below without Jain.

The ordinary intervals have a common pivot $v$ by pairwise intersection. If there are none take a middle site. At an internal pivot, $v(N-v)-3$ intervals of length at least three are possible, subtracting the singleton and two adjacent pairs. At an endpoint there are $n-2$. In both applications $n-2+B\le Q$ (use $h\le4n/25$ and $n\ge13$), so take an internal pivot.

Put $p=\min(a,v)$, $q=\min(a,N-v)$. Exactly $pq$ possible intervals contain $J$ and the pivot. If none occur, then
$$
 I+C\le v(N-v)-3-pq+B.
$$
For $a\le v\le N-a$ the saving from $Q$ before adding $B$ is at least $a^2$. For $v<a$, use $v(N-v)-pq=v(N-a-v)\le\lfloor(N-a)^2/4\rfloor$. The reflected bound holds for $v>N-a$. Thus this case works when
$$
 B\le\min\{a^2,\ \lfloor N^2/4\rfloor-\lfloor(N-a)^2/4\rfloor\}. \tag{1}
$$

Otherwise let $U$ be the union of the ordinary members containing $J$. It omits $l$ initial sites and $r$ final sites. Write $t=l+r$. At most $(p-l)(q-r)$ of the $pq$ intervals are still possible, hence
$$
 I\le v(N-v)-3-pr-ql+lr. \tag{2}
$$
For any assigned pair $x<y$, each crooked owner restricts to an AP on $U$. Indeed its intersections with those interval members agree between $x$ and $y$, so have a common step dividing $y-x$ and glue. Extend that grid maximally in the owner in both directions. There is a point of the owner outside the run, necessarily outside $U$.

For a consecutive pair the step is $y-x$. Two owners cannot charge the same exterior point because their intersection would have this same step, forcing the run to that point. This argument starting from the pair alone also gives the initial $n-2$ bound. In general, if two owners' steps are comparable, the larger step is the step of the intersection on $[x,y]$, hence everywhere. A shared charge contradicts maximality for that owner. Thus
$$
 C\le Mt,\qquad M=h\text{ for consecutive pairs, or } M=\sum w(y-x)\text{ in general}.
$$
This uses the [overlapping interval observation](../Extensions.md#outside-sites-and-overlapping-intervals). A shared exterior point need not give a contradiction for incomparable steps.

### Consecutive pairs

In fact (1) and $B+n-2\le Q$ suffice for any such $J$. Assume $h\ge1$. Set $u=p-l-1$, $z=q-r-1$. The intervals containing $J$ plus the charged crooked rows cost at most
$$
 (1+u)(1+z)+h(p+q-2-u-z).
$$
On $0\le u\le p-1$, $0\le z\le q-1$ this bilinear expression is maximized at a corner. The two corners with exactly one variable zero cannot beat the origin since $h\ge1$. The other two values are $pq$ and $1+h(p+q-2)\le B$, since $p+q\le N-2$. The first fits the full interval stock, the second fits the no-containing-interval calculation.

Take $a=\lceil2N/5\rceil$. Both quantities in (1) are at least $4N^2/25-1$, which dominates $4n(n-2)/25$. This proves the first assertion.

### Arbitrary pairs

Take $m=N/3$ and $a=\lceil m\rceil$. Condition (1) holds since $B\le n(n-2)/12\le 3m^2/4$, while the two terms are at least $m^2$ and $5N^2/36-1$. For (2), $l,r\le a-1<m$. We claim
$$
 (v-N/2)^2+pr+ql-lr\ \ge\ mt-t^2/4.
$$
Indeed $lr\le t^2/4$. If $p,q\ge m$ this suffices. If $v<m$, then $q\ge m$ and the lost $(m-v)r$ is covered by $(m/2+(m-v))^2\ge m(m-v)$. Reflect for $N-v<m$.

For $0\le t\le m$ the right side is at least $3mt/4\ge Mt$. For $m\le t\le2m$ it is at least $3m^2/4\ge B$. Therefore $I+C\le N^2/4-3$, giving the claimed integer bound.

## Consequences for short rows, including separated defects

Assume now a nonstarred violation $|F|>D(n)=1+\binom n2$. From [near-star](../../SharperNearStar.md) and the star or triangle classification, there are at most $s_*=n-1-\lfloor(3n+2)/10\rfloor$ pair members. There are no singletons. Consequently **at least $L(n)+1$ crooked rows survive deletion of all the charged rows**, where $L(n)=D(n)-A(n,3)-s_*$. The long-trace bounds in [Pivot.md](Pivot.md) apply unchanged to these survivors.

* On any regular cut, for $45\le n\le819$, more than $n^2/32$ surviving crooked rows have size at most 38.
* On any partition into intervals in the same range, more than $n^2/40$ survivors have no block carrying an AP trace of size at least 45. This includes partitions with irregular blocks. The separated-defect alternatives in the pivot argument apply to every oversized survivor.
* Taking every pair of a subinterval $K$ in the central fifth with $\binom{|K|}2\le4n/25$, survivors meet $K$ at most once. Any two or more hits would include two consecutive in the full row.
* At $n=100$ and a regular cut after 49, take $K=[48,53]$. Its 15 pairs fit the budget 16. At least $653-420=233$ crooked rows of size at most 26 and $653-218=435$ of size at most 38 meet $K$ at most once. These are two bounds on nested lists. Alternatively, if all the short crooked rows of size at most 38 contain a fixed $c\in[34,67]$, choose any eight other sites there and pair them with $c$. Every gap is at most 33, of width at most three. Indeed below 34 a number has at most three distinct prime factors, the only three-factor case is 30, and a two-factor case has an exponent one. At least 435 of these rows avoid all eight chosen sites. In particular no transversal of those rows avoiding $c$ can consist of eight or fewer sites from that middle third.

The chosen pairs may vary between applications. The bounds do not guarantee a common set of survivors for different choices. Short crooked rows with dispersed contacts remain an obstruction.

## Without any regular cut

Write $R=L(n)+1$. For every $n\ge13$, $R\ge2$. Moreover $R>n^2/32$ from 26 and $R>n^2/16$ from 98. To verify these statements use [joint_checks.py](joint_checks.py) with Python 3 for the finite ranges. For $u=n-1\ge127$, the [pitch sum estimate](FourSites.md#size-and-pitch) and $s_*\le u$ give
$$
 R\ge (29/384)u^2-(9/2)u+1.
$$
This exceeds $(u+1)^2/32$ for $u\ge127$ and $(u+1)^2/16$ for $u\ge400$ by substitution and increasing differences.

Take a consecutive block $K$ of $s$ sites satisfying the consecutive-pair test with all $\binom{s}2$ pairs. At least $R$ crooked rows meet $K$ at most once. For $m\ge3$ at least
$$
 R-\left\lfloor\frac{\binom{n-s}2(n-2)}{\binom{m-1}2}\right\rfloor \tag{3}
$$
of those have size below $m$. Indeed every larger survivor uses at least $\binom{m-1}2$ pairs outside $K$, each with at most $n-2$ crooked owners. The board for this use of Jain still has size $n$.

* At 13, the exact test (1) takes $K=[6,8]$, $B=33$ and $Q=46$. At least two crooked rows hit it at most once.
* At 100, (3) guarantees 44 crooked rows of size at most 38 hitting $[48,53]$ at most once, even with no cut assumption. Of those 44, at most one of the six sites can belong to more than 22. Thus at least five of the six have at least 22 short crooked omitters each.
* For $n\ge98$, more than $n^2/32$ surviving crooked rows have size at most $1+\lceil4\sqrt{2n}\rceil$. In (3) take $m=2+\lceil4\sqrt{2n}\rceil$, so the denominator is at least $16n$.
