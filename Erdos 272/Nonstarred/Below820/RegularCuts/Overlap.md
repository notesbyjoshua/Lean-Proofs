# Short contacts across two overlapping regular intervals

A family on $[n]$ has distinct nonempty rows, every two distinct rows meet in a nonempty arithmetic progression (AP), and no point is common to all rows. An interval is regular if every trace on it is empty or an AP. In particular every interval covered by a member is regular. Put $D=1+\binom n2$. Call a member genuine if it is itself an AP and crooked otherwise.

**Theorem.** For $n\ge13$, if a regular prefix and a regular suffix overlap in at least $\lceil3n/4\rceil$ sites, then $|F|\le D$. The prefix and suffix need not be members or even covered. Equivalently, a violation cannot have that many positions in an overlap between its longest regular prefix and suffix.

**Quantitative version.** Suppose $80\le n\le757$ and $|F|>D$. Partition the board into three consecutive intervals $L,J,R$ of sizes $a,j,b$, with $a,b\ge3$ and $a+b\le n/4$. More than $n^2/64$ distinct crooked rows have a non-AP nonempty trace on $L\cup J$ or $J\cup R$. In particular, each of those rows has an unequal-gap consecutive triple that does **not** reach both tails. A row with several such defects is counted only once. The assertion applies separately to every placement.

For example at order 100 with $a=12,b=13$, at least 157 distinct rows have such a defect in $[1,87]$ or $[13,100]$. At order 700 with $a=87,b=88$ at least 7,657 do. On a regular bipartition all those defects must also cross the cut. For arbitrary families with many separated defects the count remains necessary.

The main argument is analytic. [The arithmetic check](overlap.py) compares scalar inequalities over the finite range below the [written cutoff](../LowerCutoff.md). It does not generate rows or families. The older [wider-end bound](../Extensions.md#wider-ends) charges up to $ab(n-1-(a+b)/2)$ crooked rows. Here both the number of simultaneous contacts and the AP count depend on how those contacts are distributed.

## Reduction and inheritance

Assume a violation. For $n\ge758$ use the existing cutoff. If either tail has size at most two and the corresponding prefix or suffix is regular on the full family, the [two-site theorem](TwoSites.md) already contradicts the violation. This handles the qualitative claim through order 23. Otherwise, for that claim, both tails have size at least three. In either calculation we can enlarge the tails to $a+b=\lfloor n/4\rfloor$ by shrinking the tested intervals. Doing so can only increase the number of rows passing both trace tests. Reflect to make $a\le b$. Thus $24\le n\le757$ and $j\ge2b$.

Keep the subfamily $H$ of rows passing both trace tests. All genuine rows pass. The subfamily may have common points. The following facts are used from the **original** family only.

* There is no singleton. By [near-star](../../SharperNearStar.md) there are at most $p=n-1-\lfloor(3n+2)/10\rfloor$ pair members. Indeed pair members form a triangle or a star, and an omitter of the centre contains all its leaves.
* No ordinary interval of length at least $n-2$ is a member, by the two-site theorem. This saves six from the usual ordinary count. At any pivot from 3 to $n-2$ the six longest placements all contain the pivot. Closer to an endpoint the total number of intervals through the pivot is at most $2(n-1)$, which itself suffices for $n\ge24$.

We will prove $|H|\le D$, improving to $D-\lfloor n^2/64\rfloor$ from 80. Only crooked rows are ever discarded in forming $H$.

## Counting the crooked rows

Every crooked row in $H$ meets both tails. It has at most one site in $J$, since two AP traces with at least two common sites in their overlap have the same step (use adjacent common sites there) and glue to a single AP. A **label** is a site of $J$ used by a crooked row. Put $s$ equal to the number of labels, using $s=1$ for counting if there are none.

Call the crooked triples with one site in each block the crossing triples, and denote their count by $T$. Every other crooked row has at least two sites in one tail. This includes triples with no label. Write $C$ for the number of these other crooked rows.

### Private points and a pivot in each pitch

If two distinct crooked rows share a consecutive edge of a tail trace of step $d$, they cannot share any site in the other tail. Their full intersection would have step $d\le b-1$. Crossing $J$ would then require at least two sites of $J$, since $j\ge 2b$. The same observation applies after reflection.

Assign a row counted by $C$ to its longer tail trace, breaking ties arbitrarily. Write $u,v$ for the sizes of the assigned and opposite tails and $l,t$ for the respective trace lengths, so $l\ge2$ and $1\le t\le l$. At step $d$ in the assigned tail, consider any group of rows using a common consecutive edge. The opposite traces are disjoint, so its size is at most $v$. Call a group large if its size exceeds the **minimum** $t$ in that group.

The unions of assigned traces of large groups at this pitch are pairwise intersecting. Otherwise no label could be common to a row from each group, because a common label $x$ forces the adjacent site $x-d$ in both assigned traces (or $x+d$ after reflection). Thus every cross intersection is in the opposite tail. Taking a row of minimum opposite length in the smaller group, its $t$ sites cannot meet the disjoint opposite traces of the larger group. This proves the claim. Each union is an interval in a residue line. Hence the large groups have a common pivot in one line. If none exist, use any site incident to an edge of this pitch.

Traces through the pivot cost at most $v$ per incident edge, at most two edges and only one if $2d\ge u$. For the other traces put weight $1/(l-1)$ on each edge they use. If $h$ of these traces use an edge, **each** has $t\ge h$. Otherwise these $h$ rows form a large group avoiding the pivot. So the weight at the edge is at most $h/\max(1,h-1)\le2$. The pivot removes at least one of the $u-d$ edges. Sum over $d=1,\ldots,u-1$ to obtain
$$
 C\le M(a,b)+M(b,a)=F_0,\qquad
 M(u,v)=(u-1+\lfloor u/2\rfloor)v+(u-1)(u-2).
$$
The minimum test strengthens the [earlier pivot argument](Pivot.md) in this geometry. It uses the complete disjointness of opposite traces within an edge group.

### When every crooked row has a label

In this case a row with two or more sites in one tail has only one in the other. Its label is at distance at most $u-1$ from the first tail and would have to be within $v-1$ of the second tail as well, impossible. For a given step $d$ on the first tail, the last two sites determine the label $x$ one more step on. There are at most $\min(d,u-d)$ possible labels, all in different residues. For a fixed label, all rows share the last edge and have distinct singleton sites in the other tail. If two labels occur their traces are disjoint on this side, forcing a common opposite singleton for every row at the pitch. Thus
$$
 C\le M_1(a,b)+M_1(b,a)=F_1,\qquad
 M_1(u,v)=\sum_{d=1}^{u-1}\max(v,\min(d,u-d)).
$$

### Crossing triples

At each used triple label form the bipartite graph of the two tail sites. Edges in different graphs must intersect. If only one graph occurs, $T\le ab$. If some graph contains disjoint edges then every other graph is contained in the two disjoint cross edges of that rectangle. If another graph contains both cross edges, the original graph has at most two edges and no third graph can be nonempty. This costs at most $4\le ab$. Otherwise each other graph has just one edge and the original graph must meet one such edge, giving $T\le a+b-1+s-1$. If all graphs are singletons the same bound holds. In the remaining case an intersecting bipartite graph with two or more edges is a star, and any other edge meeting two of its spokes must contain the centre since the two leaves are on the same side.

We have therefore either $T\le\max(ab,s+a+b-2)$ or a common tail centre $c$. In the latter case let $h$ be its tail size and $k$ the opposite size. We have $T\le sk$. If $T>n-2$, at least two opposite sites have at least two different triple labels each, since otherwise $T\le j+k-1\le n-2$. Every crooked row missing $c$ must contain both these sites, as it has at most one label. By [Jain's fixed-pair bound](../../Cutoff820/AllOrders/Jain.lean#L28) on the board with $c$ removed, at most $n-3$ such rows occur. A row through $c$ with another site in that tail uses an incident consecutive edge and one opposite site, costing at most $(h-1)k$ by privacy. With only $c$ there, a row counted by $C$ uses an edge in the opposite tail and no such edge can be reused. Thus
$$ C\le B=(h-1)k+\binom k2+n-3\qquad (T>n-2\text{ in the star case}). $$

A second threshold reduces the genuine AP count. Put
$$ T_*=jk-\lfloor j/2\rfloor\lfloor k/2\rfloor . $$
A nonunit AP missing $c$ leaves at least $\lfloor j/2\rfloor$ middle sites and $\lfloor k/2\rfloor$ opposite sites unused. No combination of those sites gives a crossing triple through $c$, since it would miss the AP. Hence if $T>T_*$ every nonunit genuine row of size at least three contains $c$.

## The joint AP price

For $d\ge1$ with $2d<n$, put $q=1+\lfloor(n-1)/d\rfloor$ and $S(q)=\lfloor(q+1)^2/4\rfloor-3$. The genuine rows at this pitch and of size at least three lie on one line and contain a common pivot, giving at most $S(q)$ choices as in [FourSites.md](FourSites.md#size-and-pitch).

**Tail contact.** If each such row meets a tail, put $u=\min(\lceil b/d\rceil,\lfloor(q+1)/2\rfloor)$. The number is at most
$$ P_d=\min(S(q),u(q+1-u)). $$
Indeed on the actual line, with $q'\le q$ sites, let $A,B'$ count its initial and final sites in the two tails. Each is at most $\lceil b/d\rceil$. At a pivot $w$ between the tails the number of intervals meeting a tail, even allowing short intervals, is
$$
 w(q'+1-w)-(w-A)(q'+1-w-B').
$$
It is affine there, so at most the larger of the two boundary values $A(q'+1-A)$ and $B'(q'+1-B')$. For a pivot in a tail one endpoint has at most $\lceil b/d\rceil$ choices on that side. Maximizing the full pivot product there gives the same claimed upper bound $u(q+1-u)$. For ordinary rows we can use $b(n+1-b)$.

If a crooked row misses $J$, every genuine row must meet a tail. Otherwise every genuine row contained in $J$ must contain every label. At pitch $d$ an internal row is impossible if $s>1+\lfloor(j-1)/d\rfloor$. Use $P_d$ then and $S(q)$ otherwise. Write $U(s)$ for the sum of these bounds over $d\ge2$, so $U(j+1)$ uses the tail test everywhere. When $T>T_*$ in the star case, cap either nonunit sum also by
$$
 V(h)=\sum_{d\ge2,\ 2d<n}\min(S(q),\lceil h/d\rceil q),
$$
since one endpoint of an AP through $c$ lies in its tail on the exterior side of $c$, possibly at $c$.

**Ordinary loss from the spread of labels.** With all crooked rows labelled, use
$$
 I(s)= S(n)-\max\left(6,\left\lfloor
 \frac{(\lfloor\sqrt{K}\rfloor-(b-a))_+^2}{4}\right\rfloor\right),
 \qquad K=(j+1)^2-(j+2-s)^2.
$$
For a pivot $w$ in the board let $z=|2w-(n+1)|$. Its full interval product loses $z^2/4$ from $(n+1)^2/4$. The number of its intervals contained in $J$, before removing short intervals, is at least $((j+1)^2-(z+b-a)^2)_+/4$ by translating the pivot. At most $(j+2-s)^2/4$ of them contain all $s$ labels by counting endpoints around their span. Thus the total loss before removing short intervals is at least
$$
 \tfrac14\big(z^2+(K-(z+b-a)^2)_+\big)
 \ge \tfrac14(\sqrt K-(b-a))_+^2
$$
by considering $z+b-a$ below and above $\sqrt K$. For $3\le w\le n-2$ all six forbidden long intervals pass through $w$ and reach the tails. Hence they give **six further losses** disjoint from the internal interval loss. This more than pays the subtraction of three in $S(n)$, even when a short interval was already lost. Separately the usual length-at-least-three stock loses six by the same long-interval exclusion. Take the better bound. At an endpoint or its neighbour, $2(n-1)$ bounds the entire stock and suffices since $\sqrt K\le j+1\le n-5$. The formula also works for no crooked rows with $s=1$.

## Assembly and checks

Before adding $p+T$, an upper bound on $|H|$ with pairs and crossing triples set aside is
$$
 \max\big\{b(n+1-b)+U(j+1)+F_0,\quad I(s)+U(s)+F_1\big\}.
$$
The two entries correspond to having some unlabelled crooked row and to having none. For a star with $T>n-2$ cap both $F_i$ by $B$. For $T>T_*$ in that case additionally cap both $U$ sums by $V(h)$. The checker tries the general triple bound and, for both orientations of a star, the bounds $\min(sk,n-2)$, $\min(sk,T_*)$ when $sk>n-2$, and $sk$ when $sk>T_*$ and $sk>n-2$. The small-star test is needed even when $sk$ is large, because this is merely the number of possible positions.

Run `python3 -B overlap.py` here. The check passed 34,040 choices of order and smaller tail. The only other varying scalar is $s$ from 1 to $j$. The check uses the lower end of a range for the nonincreasing AP bounds and the upper end for the triple capacities, bisecting if needed. The prefix sum for $U$ applies each pitch loss starting at $2+\lfloor(j-1)/d\rfloor$. All calculations are integer upper bounds, including the downward rounding of the loss.

### What this says about dispersed short rows

Let $E$ be the rows failing at least one of the two tests. Every row of $E$ is crooked, so for any four sites $W$ and $m\ge3$,
$$
 \#\{A\in E:|A|<m,\ |A\cap W|\le1\}
 \ge 1+\lfloor n^2/64\rfloor-6(n-2)
 -\left\lfloor\frac{\binom{n-4}2(n-2)}{\binom{m-1}2}\right\rfloor.
$$
This is the quantitative range above. Indeed charge the rows with two or more hits to one of the six pairs by Jain. Each remaining large row uses at least $\binom{m-1}2$ pairs outside $W$. On a regular cut the last cost may instead be replaced by [the long-row bound](Pivot.md#sharpening-for-a-single-cut). This counts the exceptional subfamily directly. The [four-site theorem](FourSites.md) by itself only guarantees three exceptions in the full family.

**Simultaneous short-row consequence.** For $500\le n\le757$ with any regular bipartition, take $a=\lfloor n/8\rfloor$ and $b=\lfloor n/4\rfloor-a$. For every four-site set $W$, more than $n^2/512$ members of $E$ have size at most 64 and meet $W$ at most once. Each has a defect crossing the cut but missing at least one entire tail.

The last part of the checker takes the exact scalar maximum over label counts for these tail sizes, using the negative of the excess bound plus one for $|E|$. Subtract $6(n-2)$ and the worst [pivot bound](pivot_ranges.py) for rows of size at least 65 over the possible cuts up to reflection. The smallest ratio obtained is $540/521^2>1/512$. At 700 with cut 350 the lower bound is $18{,}180-4{,}188-10{,}464=3{,}528$. With threshold 60 instead of 65 the worst-cut lower bound at 505 is $-18$, so the calculation does not establish the size-59 variant.

The two tests leave open a family with many rows failing one or both trace conditions. In particular a single regular bipartition can have no overlap at all.
