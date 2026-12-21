# How many long intersections must a large family have?

This is a written argument with a short integer check. It uses previously proved bounds from the repository. The new parts have not been formalized.

Let $F$ be a nonstarred family on $[n]$ with nonempty AP intersections between distinct members. Assume
$$
 |F|\ge D=\binom n2+2.
$$
Write $a$ for the minimum member size. Call a subfamily $H\subseteq F$ **bounded by $k$** if all its distinct intersections have size at most $k$. There is no restriction on individual member sizes. In particular $H$ can have a common point.

## Results

**Deletion theorem.** In the following ranges every subfamily bounded by $k$ must omit at least the indicated number of members of $F$. The third column is the minimum guaranteed over the whole range through 819. Each order has its own bound.

| $k$ | From $n$ | Minimum deletions | Deletions at 819 |
|---:|---:|---:|---:|
|8|139|29|25109|
|9|174|45|24478|
|10|213|55|23854|
|11|256|53|23236|
|12|315|57|22623|
|13|372|211|22015|
|14|474|71|21410|
|15|586|93|20808|
|16|684|66|20209|
|17|816|311|1625|

For $200\le n\le819$ the bound at $k=8$ is at least $0.0148n^2$. This forces at least $\lceil0.0074n^2\rceil$ disjoint pairs of members, each pair sharing at least nine points. Indeed take a maximal matching in the graph joining members whose intersection exceeds eight points. Deleting the matched vertices leaves a subfamily bounded by eight. The pairs are disjoint as pairs of members. They may share ground points and use the same progressions.

**Short members.** If $F$ itself is bounded by eight the following hypotheses suffice to contradict $|F|\ge D$. Higher orders are covered by the first table and the [existing theorem](../Cutoff820/Main.lean).

| $a$ at most | 2 | 3 | 4 | 5 | 6 | 7 | 8 | arbitrary |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| First order covered |48|57|72|88|104|119|135|139|

**Common endpoints.** In the pair-free common-endpoint branch of the [preceding reduction](Progressions.md#forced-members-in-case-4), the seven forced members already contradict the target excess for $n\ge47$ when intersections are bounded by eight. The optional eighth member is unnecessary. This result uses the forced trims and triple. The existence of the two full progressions alone does not supply these hypotheses. In applying the preceding reduction one must retain its separate long-intersection alternative.

## Two parameters from the whole family

For each point take the minimum size of a member omitting it. Let $s$ be the largest of these minima and $c$ a point attaining it. Every member of size below $s$ contains $c$. The [near-star theorem](../SharperNearStar.md) gives at least four omitters at each point and
$$
 2\le a\le s\le n-1-\lfloor(3n+2)/10\rfloor.
$$
In particular no singleton is possible. All size and omission parameters here belong to $F$, even when estimating a much smaller $H$.

There are at most $p=\max(s,3)$ pair members. Pairwise intersecting edges form a star or a triangle, and each omitter of a star's hub contains every leaf. If $H=F$ is bounded by $k\ge8$, then $p$ can be reduced to $\min(k,\max(s,3))$ by intersecting two such omitters. Also $4s\le n+6k$ in this case, by the first two inclusion-exclusion terms for four omitters at $c$.

## APs and the cost of a long window

For steps $d\ge1$ write $m_d=1+\lfloor(n-1)/d\rfloor$. Use the finite sums
$$
 S=\sum_{i=3}^k\sum_{d:m_d\ge i}\min(i,m_d+1-i),\quad
 L=\sum_{d:m_d\ge k+1}\min(k+1,m_d-k),\quad
 Q=\sum_{d:m_d\ge k+1}(n-kd).
$$
AP members at a fixed step are intervals on one residue class with a common pivot. This follows by taking the largest left endpoint. Thus at most $S$ AP members have size three through $k$. Each AP member of size at least $k+1$ in $H$ can be assigned a length-$k+1$ window through that pivot at its own step. These windows are distinct because $H$ is bounded by $k$. Thus the actual long AP count $J$ is at most $L$. Put
$$
 A=p\,\mathbf1_{a=2}+S\,\mathbf1_{a\le k}.
$$
At most $A+J$ members of $H$ are APs. The bound is linear in $n$ for fixed $k$.

Crucially, among **all** members of $H$ at most $Q$ can contain any AP of length $k+1$. No two can use the same one. Hence at most $Q-J$ non-AP members contain one. The difference between $L$ and $Q$ matters when pricing these exceptions.

## First contacts

Call a member crooked if it is not an AP. Let $\delta(B)$ be its size minus its longest AP length. We use two fixed-pair inequalities already established in the repository. For crooked members containing a specified pair of gap $g$ on a retained board of $b$ points, the total of $\min(j,\delta)$ is at most $b-2+C_j(g)$. Use $C_1=0$ by [Jain's fixed-progression bound](../Cutoff820/AllOrders/Jain.lean#L28). For $j\ge2$ use [bridge_all](../Cutoff820/AllOrders/BridgePairs.lean#L498) with the [positive-part correction](../Cutoff820/AllOrders/WeightedContacts.lean#L150)
$$
 C_j(g)=\sum_{b\mid g,\ b\ge2}
 \max\{0,j(\rho_g(b)+2\eta_g(b))-\varphi(b)\}.
$$
Here $\rho_g(b)$ counts prime divisors of $g$ below the least prime factor of $b$, and $\eta_g(b)$ counts prime divisors of $b$ other than the least prime factor of $g$. The sum is empty for $g=1$. The general theorem used here has no lower bound on $n$ or upper bound on $j$. Retained sites keep their original coordinates.

Let $E_j(t)$ be the sum of the $t$ largest corrections among gaps $1,\ldots,n-1$, with a second copy of gaps through $\lfloor(n-1)/2\rfloor$. This dominates the list from any single point to $t$ distinct others. Put
$$
 V_b(t)=t(b-2)-\binom t2,\qquad V=V_n(s).
$$
For crooked members through one point on $b$ retained sites that must meet a list of $t$ other sites, split by first hit. At index $i$ starting at zero, the specified pair has $i$ additional exclusions. The sum of the clipped costs is at most $V_b(t)+E_j(t)$. We may pad the list up to $b-1$ as the successive increments are nonnegative.

When $2s\le n$, order a shortest member $K$ as follows. On the family of members of size at most $s$, take the support of a point to be the members containing it. Choose as first site $x$ a point of $K$ with inclusion-maximal support. If $a<s$, choose it among those whose support contains that of $c$. This is possible since $c\in K$, and a maximal support above that of $c$ is maximal in $K$. Thus **all rows missing $x$ have size at least $s$**, also when $a=s$. The first site need not equal $c$.

Take a member of size at most $s$ missing $x$. Put a site where it hits $K$ second, then order the rest arbitrarily. Every nonfirst site has an omitter of size at most $s$ containing an earlier site. Indeed for different support use maximality to find one through $x$. For equal support use the omitter of $x$, which also misses that site and contains the second site.

Partition the crooked members of $H$ by their first hit in $K$. This is valid even when $K\notin H$. The first class has cardinality at most $V$ using an omitter of $x$. For class $i\ge1$, delete the $i$ previous sites. The contact list from the chosen omitter has length at most $s-1$. All such classes together have total clipped cost at most
$$
 R_j=(a-1)\big(V_n(s-1)+E_j(s-1)\big)-(s-1)\binom a2.
$$
The formula subtracts $(s-1)i$ for the earlier sites. It increases with $a$ for $a\le s\le n/2$, as each extra class contributes a nonnegative upper bound.

## Four simultaneous bounds

For $2s\le n$ the first bound is
$$
 |H|\le A+L+V+R_1. \tag{1}
$$
For $2\le j\le s-k$ the nonfirst crooked members without a length-$k+1$ AP cost $j$ apiece, since their size is at least $s$. Even those with such a window cost at least one. Consequently
$$
 |H|\le A+L+V+\left\lfloor\frac{R_j+(j-1)(Q-L)}j\right\rfloor. \tag{2}
$$
Indeed before substituting $L$, use $J$ in both places. The total increases weakly with $J$. This charges each exceptional member only once.

A second estimate for large $s$ uses private triples. Set
$$
 f(k)=\sum_{i=2}^{k-1}(k-i)\varphi(i),\quad
 B(t)=\binom t3-\frac{(t-1)^2 f(k)}{4(k-2)}.
$$
In a set of $t$ points with no length-$k+1$ AP, a triple whose least AP hull is contained in the set can be counted by the step of that hull. On a maximal run of length $l$ at that step, there are $f(l)$ such triples, by choosing their extreme terms and a coprime interior index. The ratio $f(l)/(l-2)$ increases for $l\ge3$, term by term. The sum of $l-2$ over runs of length at least three is the number of three-term APs, at most $(t-1)^2/4$ by counting pairs reflected about each ranked centre. This gives at least $B(t)$ triples lacking their hull. Each is private to its owner since an AP intersection containing a triple would contain the hull. Every crooked member has at least one such triple by taking consecutive points with unequal adjacent gaps.

If $2s(s-1)(k-2)\ge(2s-1)f(k)$ then $B(t)$ increases weakly for integral $t\ge s$ by taking forward differences and using the increase of $t(t-1)/(2t-1)$. Use $b=\max(1,\lceil B(s)\rceil)$ in that case and $b=1$ otherwise. Counting the nonfirst crooked members by their private triples or their long windows gives, for $k<s\le n/2$,
$$
 |H|\le A+Q+V+\left\lfloor\binom n3/b\right\rfloor. \tag{3}
$$

Finally suppose $s^2>kn$. Among $H$ take the $m$ members missing $c$, and retain any $s$ points in each. If the site counts are $d_i$, then
$$
 m^2s^2/n\le\sum d_i^2\le ms+m(m-1)k.
$$
The crooked members through $c$ number at most $V$ using a shortest omitter of $c$. Thus
$$
 |H|\le S+L+p+V+\left\lfloor\frac{n(s-k)}{s^2-kn}\right\rfloor. \tag{4}
$$
This works also for $2s>n$, where the other formulas are unused. All the checks have $4k<n$, so (4) is available throughout that range.

## Two progressions with common endpoints

In the pair-free branch the forced members include, in translated and scaled coordinates, the seven-term progression $U=\{-6,-4,-2,0,2,4,6\}$, its two single-end trims and $T=\{-3,0,3\}$. Hence $a=3$. When $s>6$, every site attaining $s$ must lie in $T$ and both trims, so $c=0$.

An omitter of zero meets $\{-3,3\}$ and also meets $X=\{-4,-2,2,4\}$. Otherwise it would need both extremes of $U$ to meet the two trims. In the five-term member $\{-6,-3,0,3,6\}$ it would then contain both extremes and at least one of $-3,3$ but omit 0, impossible for an AP trace. In particular we have used the five-term member as well as the stated triple and trims.

Use the list $0,-3,3$ as the first partition. In the last two classes take $X$ as second list. Thus for $s>6$ replace $R_j$ in (1) and (2) by
$$
 2\big(V_n(4)+E_j(4)\big)-12.
$$
All nonfirst members still have size at least $s$. For $s\le6$ use the general estimate. This argument needs no assumption about the step's divisibility.

## Repetition of a single progression

A stronger count uses an upper bound $r$ on the number of members of $H$ containing any particular $(k+1)$-term AP. We now allow intersections larger than $k$. The case $r=1$ is equivalent to the earlier restriction because every intersection is an AP.

For $k=8$ the following table gives the necessary concentration in any counterexample. The last column is a lower bound on how many members must be deleted to make the multiplicity of **every** nine-term AP at most $r$.

| $n$ | $r$ | Members forced on some one nine-term AP | Minimum deletions |
|---|---:|---:|---:|
|150–199|2|3|6|
|200–249|4|5|123|
|250–299|7|8|139|
|300–349|10|11|126|
|350–399|14|15|201|
|400–499|20|21|110|
|500–599|27|28|1228|
|600–699|33|34|3046|
|700–819|39|40|4624|

In the last range, for instance, there are at least 116 mutually disjoint groups of 40 members each, every group containing a common nine-term AP. The common AP may vary from group to group or repeat. Greedily remove such groups until no more remain. At least 4,624 deletions were necessary, so at least $\lceil4624/40\rceil$ groups were removed.

Here are the changes to the proof. Use only bounds valid for arbitrary $H$. Set $Q'=rQ$ and replace $L$ by
$$
 L'=\sum_{d:m_d\ge k+1}\min\left\{r\min(k+1,m_d-k),\left\lfloor (m_d+1)^2/4\right\rfloor\right\}.
$$
The first quantity allows each pivot window to be used $r$ times. The second counts all intervals through the pivot by the product of possible left and right endpoint counts. The actual number $J$ of long AP members thus satisfies $J\le L'$. At most $Q'-J$ incidences of length-$k+1$ windows remain for crooked members. Formula (1) uses $L'$ directly.

For (2), if a nonfirst crooked member has $\delta=i<j\le s-k$, a longest AP in it supplies at least $s-i-k$ different length-$k+1$ windows. Its shortfall from cost $j$ satisfies
$$
 j-i\le\frac{j-1}{s-1-k}(s-i-k).
$$
This is equivalent to $(i-1)(s-k-j)\ge0$. Use the resulting total refund $(j-1)(Q'-J)/(s-1-k)$ in place of $(j-1)(Q-J)$ in (2). As before substitution of $L'$ for $J$ gives an upper bound. Rounding the refund down before adding to the integer $R_j$ and dividing by $j$ gives the same final floor.

For (3) take any $k\le l<s$. Nonfirst crooked members with a progression of length at least $l+1$ each use at least $l+1-k$ windows. The others pay the private-triple bound $b(s,l)$ from (3) with $l$ replacing $k$. Thus
$$
 |H|\le A+V+L'+\left\lfloor\frac{Q'-L'}{l+1-k}\right\rfloor+
 \left\lfloor\frac{\binom n3}{b(s,l)}\right\rfloor.
$$
The coefficient of $J$ before rounding is again nonnegative. The checker tries only $l\le k+21$, including the original $l=k$.

For (4), the excess of an intersection's size over $k$, if positive, is at most the number of length-$k+1$ windows shared by its two members. This follows by sliding consecutive windows along the intersection. Summing over ordered pairs of distinct members gives an excess at most $Qr(r-1)$. The truncated sizes in the Cauchy argument can only reduce this excess. Solve
$$
 (s^2-kn)m^2\le n(s-k)m+nQr(r-1)
$$
when $s^2>kn$ and take the floor of the positive root as the new omitter bound. The root is evaluated by integer square root. This completes the multiplicity calculation.

### Where the repeated members can meet an avoider

For a progression $P$ of at least two terms, write $d$ for its step and $u(P)$ for its multiplicity in $F$. Let $\mathcal E(P)$ consist of its two possible one-step extensions at either end, where on the board, and its same-endpoint refinements of step $d/p$ for each prime $p\mid d$. Every strictly larger AP containing $P$ contains at least one of these. If the step is unchanged this follows at an end, and otherwise the quotient of the steps has a prime divisor.

For any member $B$ disjoint from $P$,
$$
 u(P)\le |B|+\sum_{Q\in\mathcal E(P)}\max(0,u(Q)-1).
$$
Start with the $u(P)$ containing members as separate groups. For each $Q$ merge all groups represented among its $u(Q)$ containing members. This costs at most $\max(0,u(Q)-1)$ groups. After all mergers, members of different groups have disjoint remainders outside $P$. Otherwise their AP intersection strictly contains $P$, and the corresponding extension would have merged them. Every group needs its own point of $B$, proving the inequality.

For example, if $P$ is an ordinary nine-term interval in 40 members and a triple member misses it, some one-step extension has multiplicity at least 20. For an inclusion-maximal progression contained in at least two members, every member of size below $u(P)$ must meet $P$. In this last case the remainders outside $P$ are pairwise disjoint.

## Numerical scope and reproduction

Run [check_separation.py](check_separation.py) with standard Python 3. The program checks integer bounds on $n,s$ and at most eight clipping levels. It never lists candidate members, families or placements of the forced progressions. For each $s$ it suffices to test the largest feasible $a$ in the ranges $a=2$, $3\le a\le k$, $a>k$, by monotonicity of $R_j$ and constancy of $A$ within each range. In the short-member calculation the bound on $a$ also limits these ranges. Early skips only discard upper bounds already below a previously considered value.

For the deletion table, the code maximizes the smallest applicable bound over the permitted parameters, then subtracts it from $D$. For the short-member and common-endpoint tables it takes $H=F$, so a positive difference gives a contradiction. The latter check runs only through 56 because the triple bound covers higher orders through 138. The proof at 820 supplies the unbounded tail of the cardinality statement.

The conclusions here concern cardinality. They do not prove the full pair-shadow conjecture. The forced high multiplicity is on a nine-term AP, whose containing members may split among several longer progressions. The argument does not transfer the original multiplicity unchanged to an inclusion-maximal shared AP. This is an open step in using the disjoint remainders.
