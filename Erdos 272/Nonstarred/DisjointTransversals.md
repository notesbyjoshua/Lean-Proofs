# Two disjoint transversal pairs in a compressed family

A transversal meets every member of a family. Recall that a compressed family contains every nonempty proper subset of a member that is compatible with all the other members. The compression argument in [STATUS](STATUS.md) allows restriction to such families at a fixed cardinality.

**Theorem.** A compressed nonstarred admissible family with two disjoint two-point transversals has at most $\binom n2+1$ members. Thus its two-point transversal graph cannot contain a two-edge matching if the family is a counterexample to the desired upper bound.

## Four membership patterns

Suppose $T=\{a,b\}$ and $U=\{c,d\}$ are disjoint transversals. Neither can be an actual member, since each misses the other. If a transversal pair is contained in any family member, compression forces it to be a member. Indeed it meets all the other members, and its nonempty intersections have size at most two. Therefore neither $T$ nor $U$ is contained in a member. Every member contains **exactly one point of each transversal**.

There are four patterns, indexed by the endpoint chosen in each pair. Nonstarredness requires both endpoints of each transversal to appear among the patterns. The support is therefore two opposite patterns, any three patterns, or all four patterns. A pair member can occur only in a pattern whose opposite is unused. Hence there is at most one pair member, and it can occur only when the support consists of three patterns. These deductions about actual pair members and the compression implication are checked in [TransversalReduction.lean](TransversalReduction.lean).

## Counting the slots

For each cross pair $x,y$ with $x\in T$, $y\in U$, use the [three-anchor witness catalogue](ThreeAnchors.md#witness-catalogue-for-non-aps) for the fixed pair $x,y$. Discard any candidate triple containing either of the two unselected anchors. A defective triple in a member with pattern $(x,y)$ has not used either unselected anchor, so this retains at least one private triple for every non-AP. When the occupied patterns are fixed, take the union over their catalogues. Privacy gives a distinct slot for each non-AP member.

The APs of length at least three eligible for pattern $(x,y)$ form a catalogue of all APs containing $x,y$ and avoiding the two unselected anchors. The catalogues for different patterns are disjoint. The total over all four patterns can be evaluated by inclusion-exclusion as
$$
 \sum_{\text{cross pairs}} P(x,y)
  -2\sum_{\text{anchor triples}} T(x,y,z) + 4\,Q,
$$
where $P$ and $T$ are the exact AP counts in [ThreeAnchors.md](ThreeAnchors.md#ap-catalogue-and-forbidden-combinations) and $Q$ counts APs containing the four anchors. An AP through three anchors is counted twice by the cross terms, and an AP through all four is counted four times by the cross terms and eight times by the triple subtraction.

Before generating the filtered lists, bound the number of AP members by the lesser of the exact eligible count and the progression cap $S(n)$, and bound the number of non-AP members by the sum of the unfiltered witness catalogue sizes. If needed, generate the exact filtered witness unions and AP catalogues separately for each of the seven possible pattern supports. A catalogue AP containing a witness triple conflicts with use of that triple. Two disjoint catalogue APs also conflict. A matching of $k$ such conflicts, each using different slots, certifies savings of at least $k$ from the sum of the AP and witness slots. The solver checks the produced matching and uses the bound it certifies, regardless of optimality.

## Coverage of the finite range and tail

For a coarse bound, suppose the fixed cross pair has distance $m$ and has $L$ and $R$ ground points strictly outside its endpoint interval on the respective sides. Define
$$
 C_m(t)=\sum_{j=1}^{t}(\tau(\gcd(m,j))-1).
$$
The unfiltered catalogue has size at most $n-2+I(m)+C_m(L)+C_m(R)$, where $I(m)$ counts incomparable divisor pairs. Indeed the first case of the catalogue costs $n-2$, the last costs $I(m)$, and an outside point at distance $j$ from the nearer endpoint can be used in the middle case only by a proper divisor of $\gcd(m,j)$. Here $L+R=n-1-m$. Maximizing over $m,L,R$ yields a position-independent bound for each of the four cross pairs.

For $6\le n\le649$, the exact checker skips a row if this coarse bound together with $S(n)$ and one pair already suffices. Otherwise it checks every split of every four anchors into two pairs. The last unresolved coarse row is 122. The exact calculation closes them all. Only rows through 32 require filtered catalogues, and rows through 24 require conflict matchings. The independent Python replay uses masks for AP catalogues and checks the entire nontrivial filtered range separately.

For $n\ge650$, the old fixed-pair bound is at most $n(H_n+3)$ for each of the four cross pairs. With $S(n)\le 5n^2/12+nH_n$ this gives at most $5n^2/12+n(5H_n+12)+1$ members. This is at most $\binom n2+1$ because $n/12\ge5(1+\log n)+25/2$ in that range. At 650 use $\log650<7$, verified by $\sum_{j=0}^7 7^j/j!=47273/72>650$, and the margin increases thereafter. The prior small-order analytic proof covers $n\le5$.

## The remaining transversal graph

The [three-anchor theorem](ThreeAnchors.md) rules out triangles of transversal pairs. Together with the result here, the graph in a compressed counterexample is empty or a star. In fact, if two edges share centre $c$, any edge avoiding $c$ must meet both of those edges and so must join their leaves, which would complete a triangle.

There is an additional intersection constraint on transversal edges that are in the shadow. A defective triple proper inside a member must be disjoint from some other member. Privacy means its intersection with any other member has at most two points. If all these intersections were nonempty the triple would be compatible with every other member and compression would require its inclusion, contradicting its defective intersection with its owner. Consequently, any member of size at least four containing both endpoints of a transversal pair contains the gcd hull of every triple through that pair. In particular if the pair is consecutive, that member is an interval. This also removes the first case of the fixed-pair witness catalogue for large non-AP members containing a transversal pair.

The empty-graph case cannot be dismissed on compression and short avoiders alone. On $[7]$ the Fano lines
$\{123,145,167,246,257,347,356\}$
form a compressed nonstarred admissible family. Each line meets a different line at each of its points, so no proper subset is compatible with all other lines. Each pair of points lies on just one line and misses two lines. Every point has four avoiders, each of size three. The size of this example is only seven, and its pairwise intersections have size one.

## A cutoff for stars with many missing edges

Fix a centre $c$. Let $G$ be its avoiders, $L$ the set of neighbours of $c$ in the transversal graph, and $M$ the neighbours $x$ for which $\{c,x\}$ is absent from the family. Put $k=|L|$ and $m=|M|$. Then
$$
 L=\bigcap_{B\in G} B.
$$
A pair $\{c,x\}$ meets all members containing $c$, so it is a transversal exactly when every avoider contains $x$. If $|G|\ge2$, fix $B_0\in G$ and write $L$ as the intersection of the APs $B_0\cap B$ for $B\in G\setminus\{B_0\}$. Intersecting intervals subject to congruences gives an AP or the empty set. In particular, the leaves of a nonempty transversal star form one AP, and $k$ is at most the size of the shortest avoider. In the empty-graph case, the avoiders of every centre themselves have empty total intersection.

There is also an order-dependent lower bound on the number of avoiders. In the [rooted count](NearStar.md#counting-the-rooted-members), there are exactly $k-m$ actual rooted pair members. The rooted triples, larger non-APs and larger APs together cost at most $\binom{n-1-m}{2}+p_c$, since the $m$ missing leaves are outside the rooted support. Here $p_c$ is the count of positive lines. Their five-term windows require $2d\le\min(c-1,n-c)$, so
$$
 |G|\ \ge\ \binom n2+2-(k-m)-\binom{n-1-m}{2}
              -\left\lfloor\frac{\min(c-1,n-c)}2\right\rfloor
$$
in a counterexample. In particular an empty graph requires at least $n+1-\lfloor\min(c-1,n-c)/2\rfloor$ avoiders at every point $c$. The two endpoints each require at least $n+1$ avoiders.

**Proposition.** A compressed counterexample has $4m<n$ at every centre. The estimate below is analytic for $n\ge32$, and for interval leaves at $n\ge15$. A finite count of AP positions handles $9\le n<32$. Orders through eight are covered by the exact small-order bounds.

Suppose $m\ge n/4$ and write $L=\{a,a+d,\ldots,b\}$ with $b-a=d(k-1)$. Every member containing $c$ avoids all of $M$, by compression. The [rooted-shadow bound](SharperNearStar.md#rooted-resources-and-few-avoiders) bounds these members by the number of pairs on their support, at most $\binom{n-m}{2}$. It remains to count $G$, for which we may assume $|G|\ge4$ by the near-star theorem.

If $d=1$, AP avoiders are intervals containing $[a,b]$. If $c$ lies between the extremes there are none. Otherwise they are contained in one side of $[n]\setminus\{c\}$, of length at most $n-1$. The two endpoint choices thus have product at most $\lfloor(n-k+1)^2/4\rfloor$. A non-AP avoider has a defective triple through a fixed consecutive pair of leaves. Indeed, if each third point gave its full hull through that pair, the avoider would be an interval. The third point is outside $L$, since otherwise the triple lies in every avoider and is not private. There are at most $n-1-k$ such points. Writing $x=n-m\le 3n/4$ and using $k\ge m$, the total upper bound is
$$
 \binom{x}{2}+\frac{(x+1)^2}{4}+x-1
 =\frac{3x^2}{4}+x-\frac34
 \le\frac{27n^2}{64}+\frac{3n}{4}-\frac34
 \le\binom n2+1
$$
for $n\ge15$. The last difference is $(5n(n-16)+112)/64$, which is positive at 15 and increasing thereafter.

If $d\ge2$ and $n\ge32$, then $d\le4$ since $d(k-1)\le n-1$ and $5(n/4-1)>n-1$. Set $Q=n-1-d(k-1)\le n/2+1$. An AP containing $L$ has step $e\mid d$ and at most $(Q/(2e)+1)^2$ endpoint extensions, by the product bound on the left and right choices. For $d=2,3,4$, the divisor sets have size at most three, sum of reciprocals at most $7/4$, and sum of squared reciprocals at most $21/16$. Hence there are at most $21Q^2/64+7Q/4+3$ AP avoiders. For non-AP avoiders, use the coarse private witness bound above at the fixed pair $a,a+d$. Here $I(d)=0$ and $C_d(t)\le3t/4$ for $d=2,3,4$. Thus there are at most $n-2+3(n-1-d)/4\le 7n/4-17/4$ non-AP avoiders. The total, including the rooted members, is at most
$$
 \frac{93n^2+660n+212}{256}\le\binom n2+1 .
$$
The last difference is $(35n^2-788n+44)/256$, positive for $n\ge32$.

For $9\le n<32$, enumerate the leaf AP and centre, and count its AP extensions avoiding $c$ exactly. For the first private witness case, the third point cannot be in $L$ by privacy or equal $c$ by avoidance, so use $n-1-k$ as with interval leaves. For the remaining cases use $I(d)$ and the divisor sum for the fixed leaf pair $x,x+d$, minimizing over all adjacent pairs of leaves. The rooted bound is the smaller of the pair shadow and the positive-line bound above. The short avoider bounds $k$ and supplies the upper endpoint of its loop. The finite count tests 211,573 tuples and has largest excess $-6$ at $n=12$.

~~~python
from math import comb

tested, largest_excess = 0, -32**2
for n in range(9, 32):
    for k in range((n+3)//4, n-(3*n+2)//10):
        for d in range(1, (n-1)//(k-1)+1):
            divisors = [e for e in range(1, d+1) if d % e == 0]
            incomparable = sum(i < j and j % i != 0 for i in divisors for j in divisors)
            for a in range(1, n-d*(k-1)+1):
                b = a+d*(k-1)
                leaves = range(a, b+1, d)
                witnesses = n-1-k+incomparable+min(
                    sum((x-1)//e+(n-x-d)//e for e in divisors if e > 1) for x in range(a, b, d))
                for c in range(1, n+1):
                    if c in leaves:
                        continue
                    aps = sum(not (u <= c <= v and (c-a) % e == 0)
                              for e in divisors for u in range(a, 0, -e) for v in range(b, n+1, e))
                    for m in range((n+3)//4, k+1):
                        rooted = min(comb(n-m, 2), comb(n-1-m, 2)+k-m+min(c-1, n-c)//2)
                        excess = rooted+aps+witnesses-comb(n, 2)-1
                        tested += 1
                        largest_excess = max(largest_excess, excess)
assert (tested, largest_excess) == (211573, -6)
~~~
