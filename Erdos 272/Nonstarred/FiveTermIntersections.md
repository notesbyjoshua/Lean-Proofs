# The pair-shadow bound with intersections of at most five points

**Theorem.** Let $F$ be a finite nonstarred family of distinct nonempty sets of integers whose pairwise intersections are nonempty APs. If every distinct pair of members intersects in at most five points, then $|F|\le |P(F)|+1$. Here $P(F)$ consists of the pairs lying in at least one member.

## The diagonal inequality

For a nonempty finite set $S=\{x_1<\cdots<x_s\}$, let $a_j(S)$ count its $j$-term APs and set
$$
 K(S)=\binom{s-1}{2}-a_3(S)-a_4(S).
$$
This is nonnegative, with equality exactly for APs of length at most five.

To prove this, use the 3-term APs of $S$ as vertices. Join two consecutive triples at step $d$ when their starting points differ by $d$, so their union is a 4-term AP. Every vertex has at most one predecessor and one successor, with starting points increasing along a component. Thus the components are paths, with one edge per 4-term AP. If $p$ is the number of paths, including isolated vertices, then $a_3+a_4=2a_3-p$.

Write $f_i$ for the number of 3-term APs centred at $x_i$ and $m_i=\min(i-1,s-i)$. Then $f_i\le m_i$. Also $p\ge\max_i f_i$, because no path contains two vertices with the same centre. The function $2\sum_i f_i-\max_i f_i$ strictly increases when any entry increases while the others are fixed. Consequently
$$
 a_3+a_4\le 2\sum_i f_i-\max_i f_i
 \le 2\sum_i m_i-\max_i m_i=\binom{s-1}{2}.
$$
The last identity follows by summing the increasing and decreasing halves of the sequence $m_i$.

Equality requires $f_i=m_i$ for every $i$ and $p=\max_i f_i$. In that case every path has a triple centred at any chosen point $x_j$ with $m_j=\max_i m_i$. If a neighbouring point $x_{j+1}$ is the centre of any triple, its path also contains $x_j$ as a centre. The step of that path must be $x_{j+1}-x_j$, because no centre from $S$ is strictly between them. Hence $f_{j+1}\le1$. For $s\ge6$ choose adjacent middle points with $m_j=\max_i m_i$ and $m_{j+1}\ge2$, a contradiction. For $s=4$ the two interior centres belong to the same path, so the four points form a 4-term AP. For $s=5$ the middle point is the centre of two triples, so the set is symmetric about it. Each adjacent point has one triple, whose path includes the middle point. The two triples extend from the middle point to the respective extreme points by the same step, which gives a 5-term AP. For $s\le3$ the conclusion follows from the definition. Direct counts give equality on each of the APs of length at most five.

## The incidence matrix

Let $P,V,T_3,T_4$ be the real incidence matrices from the members of $F$ to pairs, points, 3-term APs, and 4-term APs, respectively, and let $\mathbf 1$ be the all-ones column on $F$. Using the nonempty intersections,
$$
 (K(A\cap B))_{A,B\in F}
 =PP^{\mathsf T}+\mathbf 1\mathbf 1^{\mathsf T}
   -VV^{\mathsf T}-T_3T_3^{\mathsf T}-T_4T_4^{\mathsf T}.
$$
By the intersection hypothesis and the diagonal inequality, the matrix on the left is diagonal and nonnegative. If $z$ is in the kernel of $[P,\mathbf 1]^{\mathsf T}$, its quadratic form evaluates to
$-\|V^{\mathsf T}z\|^2-\|T_3^{\mathsf T}z\|^2-\|T_4^{\mathsf T}z\|^2$.
Hence $z$ is supported on AP members of length at most five and lies in the kernels of $P^{\mathsf T},T_3^{\mathsf T},T_4^{\mathsf T}$. Singletons cannot belong to a nonstarred family, so the supported lengths are two through five.

## Eliminating relations among the short AP rows

Extend $z$ by zero to all APs of lengths two through five on the ground set. For each 5-term AP centred at $c$ with step $d$, let $L_{c,d}$ be the formal linear combination of its subsets shown below, using offsets relative to $c$ in units of $d$:
$$
 [\{-2,-1,0,1,2\}]
 -[\{-2,-1,0,1\}]-[\{-1,0,1,2\}]
 +[\{-1,0,1\}]-[\{-2,0,2\}]
 +[\{-2,0\}]+[\{0,2\}].
$$
Brackets denote basis rows. In the first four terms the contribution to any subset incidence is zero unless the subset contains both extreme points. For pairs the uncancelled contribution is the extreme pair, and for 3-term APs it is the sparse triple $\{-2,0,2\}$. No 4-term AP inside the window contains both extremes. Thus $L_{c,d}$ has zero incidence on pair, 3-term AP, and 4-term AP columns.

Write $w_{c,d}$ for the coefficient of the 5-term window in $z$, taking it to be zero if the window is absent. Subtract $\sum_{c,d} w_{c,d}L_{c,d}$ from $z$. The remainder has support only on APs of lengths two through four and satisfies the same three sets of zero-incidence equations. Its length-four rows vanish by looking at their own 4-term columns. Then the length-three rows vanish by their 3-term columns, and the pair rows by their pair columns. So $z=\sum w_{c,d}L_{c,d}$.

At any fixed step $d$ with nonzero coefficients, let $c_0,c_1$ be the least and greatest centres of nonzero $w_{c,d}$. The pair $\{c_0-2d,c_0\}$ has nonzero coefficient $w_{c_0,d}$ and $\{c_1,c_1+2d\}$ has nonzero coefficient $w_{c_1,d}$. This follows because a pair of gap $2d$ is contributed only at step $d$, from a window centred at one of its two points. These pairs are therefore members of $F$. If $c_0<c_1$, they are disjoint, contradicting admissibility. Each supported step thus has a unique centre.

If some $w$ is nonzero, choose the smallest supported step $d$, with centre $c$. Both centre-to-extreme pairs of its 5-term window belong to $F$. The central 3-term AP $\{c-d,c,c+d\}$ has coefficient $w_{c,d}-w_{c,d/2}$, where the second term is zero when $d/2$ is not integral. That coefficient is nonzero by minimality of $d$, so the central triple belongs as well. A member avoiding $c$ must contain both $c-2d$ and $c+2d$ to meet the two pairs. In the 5-term window it cannot also contain either of $c-d,c+d$, since without $c$ this would give a non-AP intersection. Thus it misses the central triple, a contradiction. This forces $w=0$ and $z=0$. The matrix $[P,\mathbf 1]$ has full row rank, giving $|F|\le |P(F)|+1$.

## Consequences and scope

A counterexample must contain two members whose intersection is an AP of at least six points. In the compressed search this AP is itself a member or it is disjoint from a third member. In particular the conjecture holds at $n=6$, as no two distinct subsets of $[6]$ have an intersection of size six.

At $n=7$, an intersection of size at least six between distinct members requires one member to be $[7]$. Every other member is then an AP. The progression bound $S(7)$ in [ThreeAnchors.md](ThreeAnchors.md) gives at most $13+3+1=17$ AP members of size at least three. At most five pairs can occur in a counterexample. Six intersecting pairs on seven points form a star with all six leaves, and every avoider of the centre then contains all six leaves. The near-star upper bound applies. With at most five pairs, the total is at most $22=\binom72+1$. Thus the conjecture also holds at $n=7$.

A direct extension by subtracting the 6-term AP count is unavailable as a diagonal inequality. It would vanish on a 6-term AP, but on $[7]$ it has value $15-9-5-2=-1$. Further control of larger intersections needs a new argument.

## A sufficient condition with long intersections

Define $w_{AB}=K(A\cap B)$ for $A\ne B$ and $r_A=K(A)-\sum_{B\ne A} w_{AB}$. The positive weights are precisely the edges whose intersections have length at least six. If every $r_A\ge0$ and each nontrivial component of the positive-weight graph either contains an odd cycle or has some $r_A>0$, the same pair-shadow bound follows.

In fact the quadratic form of the left side of the incidence identity is
$$
 \sum_A r_A z_A^2+\sum_{\{A,B\}} w_{AB}(z_A+z_B)^2.
$$
For a vector in the kernel of $[P,\mathbf 1]^{\mathsf T}$, this is also the negative sum of three squared norms. Thus it is zero. A positive $r_A$ forces $z_A=0$, and each edge forces $z_B=-z_A$. Zero propagates through each component with a positive $r_A$, and an odd cycle forces zero throughout its component. The remaining support consists of isolated vertices with $K(A)=0$, so the short-AP relation argument applies. In particular, a counterexample must have either a negative $r_A$ or a nontrivial bipartite component all of whose $r_A$ are zero. This is a further local test on long intersections, without a bound yet on how often the two obstructions can occur.
