# Long intersections with an induced path

For a finite nonstarred admissible family $F$, let $P(F)$ consist of the pairs lying in some member. On the members define a graph by joining distinct members whose intersection has at least six elements.

**Theorem.** If $F$ has no pair members, every distinct intersection has at most seven points, and the long-intersection graph is a union of cliques, then $|F|\le |P(F)|+1$.

Use the same incidence matrix with diagonal $K$ as in the [five-term proof](../FiveTermIntersections.md#the-incidence-matrix). Here each nontrivial clique block is the all-ones matrix plus the nonnegative diagonal with entries $K(A)-1$, since both a 6-AP and a 7-AP have $K=1$. The isolated vertices have the nonnegative diagonal $K(A)$. Thus in a vector $z$ in the kernel of $[P,\mathbf1]^{\mathsf T}$, the point, 3-AP and 4-AP column sums vanish. On each nontrivial block the coefficients sum to zero, and any supported member has $K(A)=1$. An isolated supported member is an AP of length at most five.

In a supported nontrivial block each nonzero member has another nonzero member to balance its coefficient. They meet in at least six points, and the [diagonal classification](../EndpointAnchors/Proof.md#the-support-at-a-long-edge) shows that both are 6- or 7-APs. The classification only uses $K(A)=1$ and the presence of a 6-AP, so it applies to a clique block of arbitrary size. Any two supported long members in a block have the same step, since a common progression under unequal steps can have at most four terms in one of the two members. Two different 6-APs cannot be adjacent, so a supported block contains a 7-AP.

The [pair coefficient and alternating sums](../EndpointAnchors/Proof.md#alternating-sums-over-pairs-of-one-gap) eliminate the long support. The only change from the matching proof is the argument about partners. Take the largest supported long step $d$. At gap $6d$, each supported 7-AP of step $d$ contributes only its extreme pair. Alternation kills the contribution of every shorter AP and allows only two 7-APs of this step, with starts separated by $6d$. They touch at one point $x$ and lie in different long-intersection components. To balance each coefficient, the same block must also support a 6-AP of that step contained in its 7-AP and containing $x$, since it meets the other 7-AP. There is exactly one such 6-AP in each block, and its coefficient is the opposite of the coefficient of its 7-AP. At gap $5d$ these four rows leave one nonzero pair each on the two outside wings, with starts separated by $7d$. The only possible cancelling long step is $5d/6$, whose 7-APs lie in a single residue modulo that step. The two starts lie in different residues modulo $5d/6$ when that is integral. At least one alternating sum is therefore nonzero, a contradiction. The remaining short coefficients vanish by the pair test and the 4-AP and 3-AP columns, as in the matching proof.

A graph which is not a union of cliques contains an induced path of two edges: take a shortest path between two nonadjacent vertices in a component, and use its first three vertices. Thus if an empty-transversal-graph counterexample has maximum intersection at most seven, it has distinct $A,B,C$ with
$$
 |A\cap B|, |A\cap C|\ge6,\qquad |B\cap C|\le5 .
$$
When the maximum intersection is six, $U=A\cap B$ and $V=A\cap C$ are distinct 6-APs in $A$.

## Application at order twelve

The [earlier certificate](../EndpointAnchors/Replay.md) handles all compressed empty-transversal-graph counterexamples on $[12]$ with a pairwise intersection of size at least seven. By the theorem above, any remaining such family of 68 members contains $A$ with two distinct 6-APs $U,V\subseteq A$ and with compatible witnesses $B,C$ as displayed. The new [certificate](Replay.md) anchors $A,U,V$ and rules out all 219 root representatives up to reflection. It restricts compatible intersections to at most six everywhere, uses short avoiders at all points and both endpoint quotas, and requires every pair to be missed by some member. This closes the compressed empty-transversal-graph branch of order twelve.

The normalization to 68 members and compression are made in the full cardinal counterexample argument. If the transversal graph is nonempty, it is a star by the [transversal exclusions](../DisjointTransversals.md#the-remaining-transversal-graph). Root at its hub and one leaf. If their edge is an actual member, every member meets it. If it is absent, no member contains it by compression, so each member contains exactly one of its points. In both cases every pair not through the hub is missed by some member. The [star certificates](Replay.md#star-roots) exclude both cases. Thus $t_{\mathrm{ns}}(12)=67$ by the standard lower construction.

## Audit of other reductions in the supplied summary

**Irredundant intersection.** Suppose $B_1,\ldots,B_t$ is an irredundant subfamily with the specified intersection. Each $i$ has a witness $x_i\in\bigcap_{j\ne i}B_j\setminus B_i$. The witnesses are distinct. For $t\ge4$ drop one extreme witness $x_i$ and let $a,b$ be the extremes of the remaining witnesses. For each of the $t-3$ interior witnesses $x_j$, the step $d_j$ of $B_i\cap B_j$ divides $b-a$ and does not divide $x_j-a$. For $k\ne i,j$ corresponding to another interior witness, $d_k$ divides $x_j-a$. If the same prime explained the two failures, these inequalities would give both $\nu_p(d_j)>\nu_p(d_k)$ and $\nu_p(d_k)>\nu_p(d_j)$. Thus $t\le3+\omega(b-a)$ and $b-a\le n-2$. This proves the anchor claim with the minimum number of witnesses, without assuming a Helly property for all APs.

**Pair graphs.** For a fixed pair $p=\{u,v\}$, a member has a diagonal entry in $H_p$ exactly when it contains $u,v$ and a point in between. The corresponding off-diagonal entry detects the same event in the intersection. Hence summing over $p$ gives the incidence identity in the summary. At a non-AP member, choose a consecutive triple with unequal gaps. It is defective and private, so for the pair of its endpoints the member is an isolated vertex of $H_p$. If every $H_p$ is a union of cliques, kernel coefficients vanish at all these isolated non-AP rows. A maximal-span supported AP can then be eliminated by its endpoint component if no distinct APs with the same endpoints share an intermediate point. Any other AP contributing on that component would have to contain the same endpoints and share an interior point. Its span can be neither smaller nor larger. This confirms the stated conditional bound in the absence of pairs.

An induced path in $H_p$ has two shared APs through the endpoints with steps $d,e$. Their common portion within $[u,v]$ has step $\operatorname{lcm}(d,e)$. It contains no interior point, since the end vertices of the path are nonadjacent. Thus the lcm is $v-u$ and both steps are proper divisors of it.

**Full rank can fail.** On $[15]$ put $Q=\{6,8,10\}$. Include all ten triples on $Q\cup\{1,15\}$. For each $d\in\{1,2\}$ include the step-$d$ progression from 2 to 14 and its three trims obtained by deleting its first point, last point, or both. These eight APs all contain $Q$ and omit $1,15$. Their distinct intersections are APs, and their intersections with the triples have size at most two unless they equal $Q$. Every ground pair is missed by some triple. For either step, the signed combination with coefficients $1,-1,-1,1$ on the four windows has pair incidence exactly the single pair $\{2,14\}$ and has coefficient sum zero. Subtract the two combinations to get a nonzero row relation. This explicitly verifies the summary's caution about unrestricted full row rank even in the empty-graph branch.

**Complement anchors.** If $B_1,\ldots,B_t$ are members and $T$ is private to another member, then $T$ is disjoint from none of the complements $[n]\setminus B_i$, since otherwise $T\subseteq B_i$. Choosing one defective triple for each non-AP outside the anchors proves the summary's complement bound. For three pairwise disjoint complements, all counted triples choose exactly one point from each.

The quantitative bounds from the summary are audited and extended in the [centre-selection proof](CentreSelection.md). The separate report of 38 reflected roots is unnecessary for the new certificate, which reconstructs all 219 cases from the induced-path condition.

## A covered-core reduction for orders thirteen and fourteen

In a pair-free nonstarred family on $[12]$, $[13]$, or $[14]$, exceeding the pair-shadow bound forces a member to contain a 7-AP. This assertion is about a progression covered by a member, which need not be an intersection.

For sets containing no 7-AP, replace $K$ by $K(S)-a_6(S)$. It is nonnegative, with equality exactly on APs, as checked by the elementary count below. Every distinct pairwise intersection has at most six terms under the no-covered-7 hypothesis. The new kernel is zero on each such AP. Thus it is diagonal and nonnegative, and in a row dependence the point, 3-, 4-, and 6-AP columns all vanish. Its support is on APs of size at most six. The 6-AP columns kill the 6-AP support, and the short-AP argument then finishes, as in the [five-term proof](../FiveTermIntersections.md). This uses the same sign choice as the [archived Möbius kernel](../../N13N14/Erdos272N=13and14summary.md#signed-incidence-reduction) restricted to the no-covered-7 branch, and checks the required diagonal independently.

~~~python
from math import comb

for n, expected in [(12, (3983, 147)), (13, (7891, 175)), (14, (15631, 204))]:
    ap = [set() for _ in range(n+1)]
    for a in range(n):
        ap[1].add(1 << a)
        for d in range(1, n-a):
            mask = 1 << a
            for k, b in enumerate(range(a+d, n, d), 2):
                mask |= 1 << b
                ap[k].add(mask)
    checked = zero = 0
    for s in range(1, 1 << n):
        if any(s & t == t for t in ap[7]):
            continue
        value = comb(s.bit_count()-1, 2)-sum(s & t == t for k in (3, 4, 6) for t in ap[k])
        assert value >= 0 and (value == 0) == (s in ap[s.bit_count()])
        checked += 1
        zero += value == 0
    assert (checked, zero) == expected
~~~

At orders thirteen and fourteen there are five reflected 7-AP positions each. In an empty-graph counterexample select one covered core $T$. Every member has an AP or empty trace on $T$, by intersecting with a member containing $T$. Compression requires either selection of $T$ or a member disjoint from it. This gives two anchored branches per core position. The endpoint correction from the earlier proof also holds whenever an endpoint progression is contained in even one member: its bad triples are never defective in the covering member because the progression contains their hulls, and they cannot be private to any other member. They are excluded as members by compatibility with the covering member. The older proof's count is otherwise unchanged.
