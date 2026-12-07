# Empty transversal graphs and long intersections

Let $F$ be an admissible nonstarred family on $[n]$. Write $P(F)$ for the pair shadow. An empty two-point transversal graph implies that every pair is missed by some member and that $F$ has no pair members. The endpoint and incidence results below use only the absence of actual pair members. Compression is used separately in the finite search and the example.

## An endpoint bound from a long progression

Suppose $c$ is a ground endpoint and that a progression of $k+1$ terms starting at $c$ either is a member or occurs in the intersection of two members. Define
$$
 E(q)=\sum_{j=1}^{q}\varphi(j)-q,\qquad
 B(k)=\sum_{j=1}^{k} E(\lfloor k/j\rfloor).
$$
Then at most $\binom{n-1}{2}-B(k)$ members contain $c$. In particular, if $|F|\ge\binom n2+2$, at least $n+1+B(k)$ members avoid $c$. A six-term progression gives $B(5)=5$, making the endpoint quota $n+6$.

Reflect if necessary, translate $c$ to zero, and write the progression as $0,d,\dots,kd$. For a step $e$ let $M_e$ be the largest attained positive extent in units of $e$ among rooted AP members of length at least four, or zero if there are none. There are at most $\max(0,M_e-2)$ such members of step $e$. A rooted non-AP member of size at least four has a private defective triple, as in the [rooted count](../NearStar.md#counting-the-rooted-members). Neither a bad triple in a rooted AP nor a bad triple in the specified progression can be its private witness. In the case of two containing members it is shared, and in the case of one containing AP it is present in a member other than the non-AP owner. All these bad triples are themselves excluded as members, since each has a non-AP intersection with a larger member.

Filter the forbidden rooted triples on step $e$ by requiring that the two nonzero offsets have gcd $e$. The attained AP window supplies all primitive bad pairs in $[M_e]$. If $e=jd$ the specified progression supplies the same type of pairs in $[q_e]$ with $q_e=\lfloor k/j\rfloor$; put $q_e=0$ otherwise. The union is exactly the primitive bad pairs in $[\max(M_e,q_e)]$. For $t\ge2$ their count is $\sum_{i=1}^t\varphi(i)-2$, since the sole good primitive pair is $\{1,2\}$. At $t=0,1$ their count is zero. Since $E$ is nondecreasing, the supply minus the AP demand $\max(0,M_e-2)$ is at least $E(q_e)$, including $q_e=0,1$. The private witnesses cancel the non-AP larger members, and there are no singleton or pair members. Summing over steps proves the rooted bound. Equivalently $B(k)=\binom k2-\sum_{j=1}^k\lfloor k/j\rfloor+k$, by classifying unordered pairs by their gcd.

## Long intersections forming a matching

**Theorem.** Suppose $F$ has no pair members, all intersections of distinct members have size at most seven, and each member has at most one other member with which it shares at least six points. Then $|F|\le |P(F)|+1$.

Use the [five-term incidence identity](../FiveTermIntersections.md#the-incidence-matrix) with $K(S)=\binom{|S|-1}{2}-a_3(S)-a_4(S)$. The matrix has singleton blocks and two-by-two blocks. A six- or seven-point AP has $K=1$. The two-by-two blocks have off-diagonal entries 1 and integer diagonal entries at least 1 by the [diagonal inequality](../FiveTermIntersections.md#the-diagonal-inequality), so all blocks are positive semidefinite. If $z$ is in the kernel of $[P,\mathbf 1]^{\mathsf T}$, its quadratic form is also the negative sum of squared point, 3-AP and 4-AP column norms. All three sets of column sums vanish. A nonzero coefficient at an isolated vertex is supported on an AP of length at most five. In a two-by-two block, both coefficients vanish unless both diagonals are 1, in which case they are opposite.

### The support at a long edge

Write $s=|S|$ and use $m_i$, $f_i$, and the number of 3-AP paths $p$ from the diagonal proof. Put $D=\sum_i(m_i-f_i)$. Two adjacent centres in the sorted order can occur together in at most one path, since that path must have their gap as its step. Choose an adjacent pair of middle centres $i,i+1$ with $m_i=\max_j m_j$. Then
$$
 K(S)=2D+p-m_i\ge D+m_{i+1}-1
$$
by $p\ge f_i+f_{i+1}-1$. This gives $K(S)\ge2$ for $s\ge8$. For $s=7$, $K(S)=1$ forces $D=0$, so $a_3(S)=9$ and $a_4(S)=5$.

If a seven-point set with $K=1$ contains a 6-AP, write that AP as $0,1,\ldots,5$ in its own units. A new 4-AP has three old points, two of which occupy adjacent positions of the 4-AP. Its step is therefore an integral multiple of the original step, at most twice the original step since the three old points fit inside span five. A step-two extension adds at most one 4-AP for a fixed extra point. To go from three 4-APs to five, there must also be a step-one extension, so the extra point is $-1$ or $6$. Thus the set is a 7-AP. A supported long edge consequently consists of a 6-AP and a 7-AP extending it, or two 7-APs overlapping in six terms. In each case the two steps are equal. For two 7-APs this follows because if their steps differed then at least one would meet the other with intersection step at least twice its own, giving at most four common points.

### Alternating sums over pairs of one gap

For each supported AP $S$ and each pair $p$ define its pair coefficient
$$
 R_S(p)=\mathbf 1_{p\subset S}-\sum_{\substack{T\supset p\\T\text{ a 3-AP}}}\mathbf 1_{T\subset S}
 +\sum_{\substack{Q\supset p\\Q\text{ a 4-AP}}}(a_3(Q;p)-1)\mathbf 1_{Q\subset S},
$$
where $a_3(Q;p)$ counts the 3-APs of $Q$ containing $p$. We have $\sum_S z_S R_S(p)=0$ by the vanishing incidence column sums. On a 3- or 4-AP row $R_S$ is zero. If $S$ has step $e$ and $p\subset S$ has gap $je$, with left and right extents $l,r$ beyond the pair in units of $e$, then
$$
 R_S(p)=\mathbf 1_{l<j,\ r<j}-\mathbf 1_{2\mid j}-\mathbf 1_{3\mid j}.
$$
The two one-sided extensions and the midpoint count the 3-APs. The 4-AP correction is $+1$ when the pair is the middle consecutive pair and $-1$ when it is the extreme pair. Other positions have one containing 3-AP and contribute zero.

Fix a numerical gap $g$ and a residue $u$ modulo $g$. Take the alternating sum over pairs $\{u+ig,u+(i+1)g\}$ with signs $(-1)^i$. On a 5-AP row the only nonzero coefficients are $-1$ on the two pairs from the centre to the extremes. These are consecutive edges of one residue class at their gap, so their sum in this test is zero. There are no pair rows.

Assume a long row has nonzero coefficient and take the largest supported long step $d$. Its supported long edges use at least one 7-AP of that step. At gap $6d$ only 7-APs of step $d$ contribute after taking alternating sums, each through its extreme pair with coefficient $-1$. All those 7-APs of step $d$ share a residue modulo $d$ and their starts range over a span of at most $6d$, since they meet pairwise. To cancel at gap $6d$ they must be exactly two, with starts differing by $6d$. They touch at one point $x$. Neither can be partnered with another 7-AP, whose start would differ from its partner by $d$. Their 6-AP partners must both contain $x$, since each meets the other 7-AP.

At gap $5d$ the two 7-APs and their 6-AP partners therefore leave exactly the pairs
$$
 \{x-6d,x-d\},\qquad \{x+d,x+6d\}
$$
with nonzero coefficients. The other gap-$5d$ pair on each 7-AP cancels with the extreme pair of its 6-AP partner. The two remaining pair starts differ by $7d$, so they lie in distinct residues modulo $5d$. The only other possible contribution to these alternating sums is from 7-APs of step $e=5d/6$ when that is integral. All 7-APs of this step share one residue modulo $e$. The two starts differ by $7d$, which is not a multiple of $e$, so at least one of their residues modulo $e$ has no such contribution. Since $5d=6e$, its entire class in the alternating sum has no cancellation. This gives a contradiction.

Now all long coefficients vanish. If a 5-AP coefficient is nonzero, fix its step and take the least centre at that step with nonzero coefficient. Its left centre-to-extreme pair has nonzero residual contribution from that window alone. The pair residual equation excludes this. The 4-AP columns then kill the remaining 4-AP rows, and the 3-AP columns kill the remaining 3-AP rows. This proves full row rank and the claimed bound.

Thus an empty-graph counterexample either has some intersection of at least eight points or has a member with at least two distinct long-intersection neighbours. The conclusion is independent of compression.

## Two almost-full anchors

Suppose $A,B\in F$ cover $[n]$, with $r=n-|A\cap B|$. Each non-AP member $C$ distinct from both anchors has $u=|C\setminus A|\ge1$ and $v=|C\setminus B|\ge1$. The overlap of the two AP traces on $C$ has size $s-u-v$, where $s=|C|$. If they share at most one point or one trace has fewer than two points, then $s\le u+v+1$. Otherwise equal steps would make their union an AP. With different steps, the common progression has step at least twice that of one trace, so $s-u-v\le\lceil(s-\min(u,v))/2\rceil$. In both cases $s\le2(u+v)-\min(u,v)+1\le2r$.

In particular if two distinct members have size $n-1$, every other non-AP member has size at most four and contains the two omitted points $u,v$. Such a 4-set has a defective triple through that pair. Indeed a non-AP triple in a non-AP 4-set is defective, since its hull has at least four points and equality with the 4-set would make it an AP. If both triples through $u,v$ were APs, their third points would be chosen from $2u-v,(u+v)/2,2v-u$. The choice of the first and last gives a 4-AP. Either choice using the midpoint gives a 4-set with a non-AP deletion of $u$ or $v$, contradicting the AP traces on the two anchors. The same defective witness is immediate for a non-AP 3-set. Privacy therefore bounds the non-AP members other than the anchors by $n-2$.

If there are no pair members, this gives $|F|\le S(n)+n$ after allowing two non-AP anchors, with $S(n)$ from the [progression count](../ThreeAnchors.md#ap-catalogue-and-forbidden-combinations). For $n\ge96$, $S(n)\le5n^2/12+nH_n$ proves the desired bound using $n/12\ge H_n+3/2$. At 96, $H_{96}\le1+\log96<6$, since the exponential series through $5^6/6!$ exceeds 96. The difference $n/12-(1+\log n)$ increases afterwards. The integer bound suffices for $8\le n<96$ except at five orders. At these orders $S(n)$ alone suffices if every member is an AP. Otherwise omit the full interval, require AP compatibility with each selected almost-full anchor, and count only non-AP triples through the omitted pair as private witnesses. The largest bounds at the five exceptional orders are $35,44,54,79,134$ respectively. The earlier exact bounds handle $n<8$.

~~~python
from itertools import combinations
from math import comb

def cap(n):
    return sum(((n-1)//d+2)**2//4-3 for d in range(1, (n-1)//2+1))

def is_ap(s):
    ordered = sorted(s)
    return bool(s) and len({b-a for a, b in zip(ordered, ordered[1:])}) <= 1

exceptional = [n for n in range(8, 96) if cap(n)+n > comb(n, 2)+1]
assert exceptional == [9, 10, 11, 13, 17]
for n in exceptional:
    points = set(range(1, n+1))
    progressions = [[set(range(a, b+1, d)) for a in points for b in range(a+2*d, n+1, d)]
                    for d in range(1, (n-1)//2+1)]
    largest = cap(n)
    for u, v in combinations(sorted(points), 2):
        a, b = points-{u}, points-{v}
        count = 0
        for sets in progressions:
            eligible = [s for s in sets if s != points and (s == a or is_ap(s-{u})) and
                        (s == b or is_ap(s-{v}))]
            count += max(sum(c in s for s in eligible) for c in points)
        witnesses = sum(not is_ap({u, v, x}) for x in points-{u, v})
        largest = max(largest, count+witnesses+(not is_ap(a))+(not is_ap(b)))
    assert largest <= comb(n, 2)+1
~~~

## Compression and a limitation of endpoint data

For any AP $T$ contained in some member $A$ of a compressed family, either $T$ is a member or some member misses it. In fact for $B\ne A$, the intersection $T\cap B$ is the intersection of the two APs $T$ and $A\cap B$, and hence is an AP or empty. This gives the finite search an exact obligation for every AP subset of either anchor.

For every $n\ge9$, let $J=[2,n-1]$, $Q=\{4,5,6\}$, and $S=Q\cup\{1,n\}$. Take all intervals in $J$ containing $Q$, together with all triples on $S$. The only triple contained in an interval is $Q$, an AP. All pairs of triples meet in at most two points, and all interval intersections are intervals. Every pair is missed by some triple on $S$, and every centre has a three-point avoider. The family is compressed. Proper subsets of the triples fail to meet all other members. For an interval, any compatible subset must contain $Q$ in order to hit all the triples. If the interval is proper inside $J$, compatibility with $J$ forces the subset to be an interval, because it contains the consecutive points of $Q$. If the interval is $J$ itself, intersect the subset with the two single-endpoint trims of $J$. Both intersections must be intervals containing $Q$, so their union is an interval.

The two largest nested intervals share $n-3$ points, and each endpoint has $3n-15\ge n+1$ avoiders. The entire family has $3n-9$ members. This tests the endpoint conditions and demonstrates that the length of an interior long intersection and the endpoint lower quotas can both be large below the target size. The example has only four avoiders at each point of $Q$, so it does not meet the stronger interior-centre quotas.
