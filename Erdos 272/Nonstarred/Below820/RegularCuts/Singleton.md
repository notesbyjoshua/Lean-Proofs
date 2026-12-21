# Singleton contacts and dispersed defects

Let $F$ consist of distinct nonempty subsets of $[n]$ with empty total intersection and with every two distinct members meeting in a nonempty arithmetic progression (AP). Write $D_n=1+\binom n2$. A member is genuine if it is an AP and crooked otherwise.

## Results outside Lean

**Interval theorem.** Suppose $n\ge13$ and $|F|>D_n$. For **every** nonempty interval $U$ there is a crooked row left over after deleting all crooked rows of the form
$$
 \{x\}\cup A,\qquad x\notin U,\qquad A\subseteq U\text{ an AP of size at least three}. \tag{1}
$$
From order 86 more than $n^2/400$ crooked rows are left over for every $U$. The exterior sites may be on both sides, with no constraint on how many rows use either side. The interval need not be regular, covered by a member, or contain the ordinary members. This last freedom is important for a cut in the middle of the board.

Equivalently, a common interval for which **every** crooked row has the form (1) suffices for the target upper bound from order 13. On a regular interval a leftover row must be a crooked triple or use at least two exterior sites. On an arbitrary interval it may instead contain a defect inside.

**Dispersed defects.** Suppose the crooked triples are absent or have empty common intersection. From order 98 there must be a leftover row of size at least four for every $U$. From order 102 there are more than $n^2/400$ such rows for each $U$. When there are no crooked triples the original 13 and 86 thresholds apply.

There is also a consequence without choosing any interval. For each crooked row of size at least four, try deleting its first or last point to get an AP. At most one deletion works, since the two resulting APs would share at least two consecutive interior points and glue. Call a successful deletion's removed point its label and the remaining AP its core. Let $H$ count rows of size at least four for which neither deletion works, among crooked rows only.

Two successful rows are incompatible if no interval contains their two cores and avoids both labels. Let $m$ be the size of **any maximal matching** of incompatible pairs of rows. If $T$ counts crooked triples, then a violation requires
$$
 T+H+2m\ge1\quad(n\ge13),\qquad T+H+2m>n^2/400\quad(n\ge86).
$$
When the crooked triples have empty common intersection and occur, one can omit $T$ from these conclusions from 98 and 102 respectively.

Indeed after removing the matched rows all remaining successful rows are pairwise compatible. The span of the remaining cores then avoids every label. A label to the left of its own core must be left of every core's first point, by pairwise compatibility. The reflected assertion holds for right labels. Take any interval if there are no remaining cores. Applying the interval theorem proves the claim. Thus dispersed positions need no presumed common cut. These counts do not bound the number of incompatible pairs from above.

For instance, at order 100 the calculation below gives $T+H+2m\ge57$. If the crooked triples occur and have no common point then $H+2m\ge43$. At 700 these bounds are 4,559 and 16,457 respectively. The orders 758 and above use the [written cutoff](../LowerCutoff.md). All new numerical checks are scalar.

### Two groups separated at one site

The incompatible pairs cannot just be isolated. Suppose $K$ is any of the lower bounds above on the number of leftover rows for every interval. Put $s=K-T-H$, omitting the subtraction of $T$ if $K$ already counts only rows of size at least four. If $s>0$, put $r=\lceil s/4\rceil$. After reflection if necessary, some site $w$ has **both** of the following properties.

* At least $r$ successful rows have a left label at or to the right of $w$. Their whole rows lie in $[w,n]$, and their cores lie strictly to the right of $w$.
* At least $r$ successful rows have a core beginning at or to the left of $w$.

The two lists are disjoint. Each pair across the lists is incompatible. Moreover each row in the second list meets every row of the first in $[w,n]$. In particular if one row in the second list has only one point in that suffix, that point belongs to the entire first list. If a row in the second list ends a defective triple strictly before $w$, the two lists also exhibit disjoint defect cut intervals as in [Cuts.md](Cuts.md#consecutive-defects).

To prove this, take $w$ equal to the $r$th smallest core start, with repetitions. There are at least $s$ successful rows since every interval leaves at least $s$ of them over. Unless the conclusion already holds, fewer than $r$ left labels are at least $w$. Remove them and the rows whose core starts strictly before $w$. At most $2(r-1)$ removals suffice. On the original list do the reflected test at the $r$th largest core end. If it also fails to produce the stated groups, the two removal lists together cost at most $4(r-1)<s$. On the remaining list every left label is strictly before all core starts, and every right label strictly after all core ends. The span of the remaining cores now contradicts the definition of $s$.

For example, at order 100 with no crooked triples and $H=0$, a violation would force two lists of at least 15 rows each, giving at least 225 incompatible pairs. If the crooked triples occur with empty common intersection and $H=0$, the corresponding minimum is 11 per list. This is a reduction to entire groups of rows and does not require finding an optimal matching.

## Counting missing ordinary intervals from both ends

Assume a violation. There is no singleton member. By [the long common interval argument](LongCore.md), there are at most $\lceil n/2\rceil$ pair members. Use
$$ S(q)=\max(0,\lfloor(q+1)^2/4\rfloor-3). $$
Genuine rows of size at least three at pitch $d$ have stock $S(\lceil n/d\rceil)$ by the [common pivot count](FourSites.md#size-and-pitch). Call the step-one rows in this count ordinary.

Fix $U$ of length $N$ with $a$ sites on the left, $b$ on the right and $t=a+b$. Write $C$ for the number of crooked rows in (1). If $t=0$ or $N<3$ then $C=0$ and only the genuine stock is needed. Otherwise fix a common pivot $v$ of the spans of **all** members. It exists by intersection of intervals and lies in $[2,n-1]$ since the family has no common site. Write $P=n+1$. The ordinary stock at this pivot is $v(P-v)-3$.

For each active left label $x$, let $z_x$ be the earliest second site of its traces in $U$, measured from the left starting at 1. Put $h_x=N-z_x$. Use reflected coordinates for right labels. Any ordinary interval starting at $x$ and reaching that second site contains the first three sites of the witnessing row. These have unequal consecutive gaps, since otherwise the entire row would be an AP. Thus that interval is forbidden. This step uses only **one** contact outside the trace. The earlier [endpoint test](Corners.md#a-restriction-at-the-two-endpoints) needed two contacts on each side.

Let
$$ W=\left\lfloor\frac{S(n)-S(N)}t\right\rfloor,\qquad
 L=\sum_{x\text{ active}}\min(h_x+1,W). $$
Then the number $I$ of ordinary members satisfies
$$ I+L\le S(n). \tag{2} $$

For a pivot outside $U$, active labels can occur only on the pivot side, and each gives all $h_x+1$ forbidden choices of the other endpoint within $U$. For a pivot in $U$ let $y_L=P-b-v$ be the number of sites in $U$ weakly to its right and $y_R=v-a$ the corresponding number to its left. A left label gives $\min(h_x+1,y_L)$ forbidden choices ending in $U$. A right label gives $\min(h_x+1,y_R)$ starting there. These choices are distinct and have length at least three.

Consider only labels whose proposed payment exceeds these internal choices, say $l$ on the left and $r$ on the right. They forbid in addition $lb+ra-lr$ distinct endpoint pairs with both endpoints exterior. Thus the unpaid amount is bounded by
$$ l(W-P+v)+r(W-v)+lr. $$
Maximize this bilinear expression at corners of $[0,a]\times[0,b]$. Adding $v(P-v)$ and maximizing in the integer pivot gives at most
$$ \max_{s\in\{0,a,b,t\}}\{\lfloor(P-s)^2/4\rfloor+sW\}. $$
For the corner $(a,b)$ complete the square with linear coefficient $P+a-b$. The displayed sequence is discretely convex in $s$, since the successive drops in $\lfloor j^2/4\rfloor$ on decreasing $j$ are $\lfloor j/2\rfloor$. Both endpoints are at most $\lfloor P^2/4\rfloor$ by the choice of $W$. Subtracting the three short placements proves (2).

## What a label pays for

Fix the step $d$ of a trace in (1). It satisfies $2d<N$. Traces are intervals on residue lines in $U$. For each label on each line, traces of this step have disjoint consecutive edges. Sharing an edge would force the common AP through the exterior label to have step $d$ and to fill the entire gap to the trace. Both owners would then be genuine. Traces with different labels must meet inside $U$.

Set
$$
 D=\lfloor(N-1)/2\rfloor,\quad E=\lfloor(N-1)/4\rfloor,\quad
 m=\lceil N/d\rceil,\quad g=\lfloor(m-1)/2\rfloor,\quad f=\min(2,g).
$$
There are at most $g$ traces for one label on one line, by their disjoint edges. Mark one row per active label and pitch, and mark a second for that label if there are two traces on the same line. When one label uses multiple lines it suffices to mark just one in total at that pitch. Write $m_x$ for the total number marked for $x$. The first mark requires $h_x\ge d$, and a second requires $h_x\ge3d$. Indeed two edge-disjoint intervals of at least three sites on the same line have the earlier second site at least three steps from the far end. Therefore
$$ m_x\le F(h_x)=\min(D,h_x)+\min(E,\lfloor h_x/3\rfloor). $$

For any $0\le u\le1$ give each marked row weight $u$, all other counted rows weight 1. If the weight total is $B$, then
$$
 I+C\le S(n)+B+t\max\left(0,\max_{1\le h<N}\{(1-u)F(h)-\min(h+1,W)\}\right). \tag{3}
$$
This follows by adding back the missing weights and using (2). The parameter $u$ is common to all pitches in each application.

### Traces on one line

If two labels are active, every trace at this step lies on the same line by cross intersection. When all labels use at most two traces there, the weight is at most $tfu$. If a label uses three or more, every other trace has to contain the full middle one of three ordered edge-disjoint traces. Thus each other label has at most one trace. This also handles a single label using three or more on one line. The price is at most $g-2+(t+1)u$ for $g\ge3$. Use the larger applicable price.

### Several residue lines and the simultaneous nonunit price

This requires a single label $x$. For $e=2,3$, call the step active if for **each** exterior site some genuine member of size at least three and step $e$ avoids that site. Write $B_0$ for the product of active steps, possibly 1. For an inactive step all those genuine members contain some exterior point, possibly vacuously. The stock loss is at least
$$
 R_e=\max(0,S(q)-i(q+1-i)+2+[i>1]),\quad
 q=\lceil n/e\rceil,\quad i=\min(\lceil t/e\rceil,\lfloor(q+1)/2\rfloor).
$$
This uses the rank of that point measured from its nearest end. On a supporting line of length at least three, an endpoint gives at most $q-2$ genuine rows and an interior root removes three short placements. The bound increases up to the middle. Use the formula also at other steps as needed.

Put $A=\gcd(B_0,d)$. A genuine step-$e$ row avoiding $x$ forces every trace to meet its residue class modulo $e$ whenever $e$ divides $d$. Consequently all the used lines are congruent modulo $A$. If $d=A$ this branch is impossible. Otherwise with $N=qd+r$ and $g_0=\lfloor(q-1)/2\rfloor$, the trace count is at most
$$ G=g_0 d/A+(g-g_0)\lceil r/A\rceil. $$
Indeed the extra sites are on the first $r$ lines in order.

Every genuine step-$d$ member of size at least three must contain $x$ since it cannot meet two different lines in $U$. For $d\ge4$ deduct $R_d$ from the price. At $d=2,3$ the inactivity loss already accounts for this.

Thus the price in this branch, after the pitch-specific deduction, is
$$ G-1+u-[d\ge4]R_d. $$
Only the first mark is used. There is no extra saving just because $t=1$. The full line through the outside endpoint can have only two sites in $U$, so excluding its traces may save nothing.

### Refinements when pair members occur

For at most three pair members use the preceding tests with pair allowance 3. Otherwise the $p$ pairs form a star centred at $c$. All rows avoiding $c$ contain all $p$ leaves.

* **Centre inside $U$.** At a fixed pitch and label there are at most $f$ traces through $c$ by edge disjointness and the room for traces in opposite directions. At most one more trace can avoid $c$, since it must contain at least $p-1$ specified leaves inside. Two traces of that label and pitch sharing two sites would share an edge. If $m<p-1$, all counted traces contain $c$, so use $tfu$. Otherwise cap $g$ by 3 in the one-line calculation and $G$ by $1+f$ in the several-line calculation.
* **Centre outside $U$.** On one line only label $c$ can have multiple traces. Each other label contributes at most one and only if $m\ge p-1$. The price is at most $g-f+u(f+(t-1)[m\ge p-1])$. A several-line case must have label $c$ and uses the previous several-line bound. For each active $e=2,3$ a genuine row avoiding $c$ contains every leaf. Hence $B_0(p-1)\le n-1$ by the common residue of the leaves. At that active step the genuine rows through $c$ still have loss $R_e$ relative to stock, while those avoiding it cost at most $\lfloor(\lceil n/e\rceil+2-p)_+^2/4\rfloor$ by the product of the endpoint choices around the leaves. Deduct the positive part of the difference. This refinement is for active steps only. For inactive steps retain $R_e$.

## Crooked triples without a common point

Consider the case where the crooked triples occur and have empty total intersection. There are at most three pair members since four would force every triple through the pair centre. For any exterior label there is a crooked triple missing it. Every trace with that label meets this fixed triple. Each of its sites lies in at most $f$ traces per label and step by edge disjointness. Hence cap both $G$ and $g$ by $3f$ in the corresponding counts.

There are at most $3n-6$ such triples. If no pair meets all, build a tree of choices to depth three, branching at each node on the three points of a triple missing all choices so far. Every triple follows some path to depth three by intersection, so there are at most $27\le3n-6$ for $n\ge13$. Otherwise take a hitting pair. At most $n-2$ triples use both. Removing the respective chosen point from the two exclusive classes gives nonempty cross-intersecting edge families on $m=n-2$ points. If one is a singleton the sum is at most $1+2m-3$. If each has at least two edges, testing against two incident edges gives at most $m$ possibilities, and two disjoint edges give at most four. Thus the sum is at most $2m$.

## Integer verification

The [checker](singleton.cpp) computes a lower bound on the leftover count. Start with
$$ 2+\binom n2-p-\sum_{2d<n}S(\lceil n/d\rceil). $$
Here $p$ is an upper allowance on the pairs. Add the step 2 and 3 losses, subtract the maximum applicable price at each trace step, then subtract the last term of (3). The per-pitch prices already include any losses at $d\ge4$. A pitch without counted rows costs at most zero beyond the genuine stock. Minimize over $B_0=1,2,3,6$ and, for the refined test, over the pair counts and locations of the centre. For each such choice any $u$ works, so take the best tested value. Integer units of $1/120$ suffice. Round the lower bound upwards only at the end.

For the basic count use $p=\lceil n/2\rceil$, $u=1/4$, refining through 55 and whenever the test does not give a positive bound. The refined values are $0,1/8,1/5,1/4,1/3,1/2,3/4,1$. For $t\le2$, if no row were left over, $U$ would be regular and contain an interval of length $n-2$, contradicting [TwoSites.md](TwoSites.md). This fallback is used at $(n,t)=(19,2),(25,1),(25,2),(37,1),(37,2)$. For the crooked-triple test use the improved trace caps and subtract $3n-6$. That test runs from 45 and uses the refined weights through 140. It does not use the two-site fallback.

All 286,825 order and exterior-size choices from 13 through 757 passed the basic positivity test including the stated fallbacks. The last failures of the basic $n^2/400$ comparison and the triple-adjusted positivity and $n^2/400$ comparisons were 85, 97 and 101 respectively. The tests use no enumeration of rows or families. Previous inputs such as the two-site theorem and the written cutoff have their own checks.

```sh
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all singleton.cpp -o /tmp/erdos272-singleton
/tmp/erdos272-singleton
```

**Open.** The argument does not exclude a star of many crooked triples, rows staying crooked after either endpoint deletion, or a large matching of incompatible label positions. A common interval meeting (1) cannot be presumed for those configurations.
