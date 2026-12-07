# Sharper near-star bound in the pair shadow

Let $F$ be a nonstarred admissible family on $[n]$, with centre $c$, rooted subfamily $F_c$, and nonempty family of avoiders $G=F\setminus F_c$. Write $P(F)$ for the union of the pairs contained in its members. Let $h=\max_{B\in G}(n-|B|)$.

**Theorem.** If $3n\ge 10h-2$, then $|F|\le |P(F)|+1$. The same bound holds at any deficit if $1\le |G|\le3$. In particular, a counterexample to either the shadow bound or the original upper bound must have at least four avoiders of every centre, with at least one of size at most $n-1-\lfloor(3n+2)/10\rfloor$.

Translate $c$ to zero, so the ground interval is $[-\lambda,\rho]$. Let $V$ be the nonzero points in the rooted members, and $U$ the nonzero points omitted by at least one avoider. The pairs of the full shadow containing zero are precisely $\{0,v\}$ with $v\in V$. Every member has size at least two since a singleton would force a common point.

## Rooted resources and few avoiders

Use the hull privacy and consecutive-gap witnesses of [Stability](Stability.md#defective-triples) and the primitive-pair inequality of [NearStar](NearStar.md#an-independent-defect-one-proof). At step $d$, let $D_d$ count rooted APs of length at least four, and let $P_d$ denote their covered bad pairs of absolute gcd $d$. A bad pair means that its rooted triple is a non-AP. If it is defective in a member, its hull is missing from that member. A private defective pair of a rooted non-AP cannot be in any $P_d$, since the pair and zero would occur in two members. Distinct $P_d$ are disjoint. Put $p_d=|P_d|$. The defect bound gives $D_d-p_d\le1$, and a line with equality contains the three windows
$$
 W_d^-=\{-2d,-d,0,d\},\qquad
 W_d^+=\{-d,0,d,2d\},\qquad W_d=\{-2d,-d,0,d,2d\}.
$$
Write $p$ for the number of these lines. The witness and window proofs in the earlier notes apply without change.

There are at most $|V|-|U\cap V|$ rooted pairs, and every rooted triple corresponds to a noncentral pair of $P(F)$. Private defective pairs chosen from the rooted non-APs of size at least four rule out their rooted triples, as do the $P_d$. Adding back the respective larger members gives
$$
 |F_c|\le |P(F)|-|U\cap V|+p.
 \tag{1}
$$
Any further distinct noncentral shadow pair whose rooted triple is forbidden can be subtracted if it is disjoint from the pairs already charged. In particular any pair with an endpoint outside $V$ is available for this subtraction, as it is outside the rooted shadow.

Suppose $r=|G|\le3$. The four points of $W_d\setminus\{0\}$ contain no three-term AP and are themselves a non-AP. Thus an avoider omits at least two of those four points from $V$. On a doubling path of $k$ positive lines, let $m_i$ count the omitted signs at distance $j_i$. Then $2\sum m_i-m_0-m_k\ge2k$. Hence at least $p$ points of $V$ are omitted, with at most one possible omission set of size exactly $p$ on $V$, given by alternating zero and two on each path and zero elsewhere. If $s$ is the number of distinct traces $B\cap V$, then $|U\cap V|-p\ge s-1$. Indeed when $|U\cap V|$ is $p$ or $p+1$ there can be at most one or two traces respectively.

At least $r-s$ distinct shadow pairs have a nonzero endpoint outside $V$. When $r-s=1$, a collision of two traces gives an avoider with a point outside $V$ and hence a pair through it. When $r-s=2$, all three traces agree. If just one pair in the shadow touches the exterior of $V$, any avoider with a point there must equal that pair, since it has size at least two. An avoider contained in $V$ must equal its trace, leaving at most two choices. Therefore at least two exterior pairs are available. Subtracting these unused rooted-triple resources in (1) proves $|F|\le |P(F)|+1$.

The same rooted-shadow count proves Hall independence for every starred subfamily $H$ of a nonstarred ambient family. Choose an ambient member avoiding the centre of $H$. In (1) use the shadow and $V$ of $H$ and use just this one avoiding member. The positive-window argument gives $|V\setminus B|\ge p$, hence $|H|\le |P(H)|$, and the same bound holds for each subfamily of $H$.

## Interval intersections at the sharper threshold

Assume $r\ge4$. Then $h\ge2$ and $3n\ge10h-2$ implies $n\ge3h$. Two avoiders have intersection size at least $n-2h+1>\lceil n/3\rceil$, since both omit the centre. A noninterval intersection therefore has step two. Every three avoiders meet in at least $n-3h+2\ge2$ points, again because their omitted sets share the centre.

If $B\cap C$ has step two, any other avoider $D$ has a step-two intersection with $B$ or $C$. Otherwise $B\cap C\cap D$, an intersection of the two intervals $B\cap D$ and $C\cap D$, would be an interval of at least two points in a single parity class. But $B$ cannot have two distinct step-two neighbors $D,E$. Those intersections with $B$ have the same parity because they meet. There are at least $\lfloor n/2\rfloor-h$ points of the opposite parity in $B$, and $D,E$ both omit all of them as well as the centre. Thus
$$
 |D\cap E|\ge n+\lfloor n/2\rfloor-3h+1 \ge 2h,
 \qquad n+\lfloor n/2\rfloor-3h+1>\lceil n/2\rceil .
$$
The first inequality follows from $\lfloor 3n/2\rfloor\ge5h-1$. For the strict one, the difference from $\lceil n/2\rceil$ is $n-3h+1-(n\bmod2)$. If $n=3h$, the threshold forces $h=2$, so $n$ is even. Hence $D\cap E$ is an interval of at least $2h$ points. It has at least $h$ points of the opposite parity, all omitted by $B$. These points do not include the centre, a contradiction. The same inequalities for all $h\ge2$, including odd $n$, are checked in [SharperNearStar.lean](SharperNearStar.lean).

Intersect one fixed avoider with all the others. These intervals intersect pairwise by the three-member bound, so they have a nonempty common interval $C_0$, the total avoider intersection. Reflect to make $C_0$ positive. For an avoider $B$, let $J_B$ be its maximal interval containing $C_0$. Any point of $B\setminus J_B$ is private among the avoiders, since sharing it would extend $J_B$ via an interval intersection. Negative points are therefore private.

## Distinct resources for the avoiders

For each positive line the good pair $\{-2d,-d\}$ lies in $W_d^-$ and is missed by some avoider, since its points occur in at most two avoiders. Its rooted triple is forbidden. These $p$ distinct good pairs pay for the surplus in (1) without using omitted points. Choose one private point from each noninterval avoider and let $X$ be their set. They belong to $U$.

If there are interval avoiders $I$, write $a_0,L$ for their least and greatest left endpoints, and $R,b_0$ for their least and greatest right endpoints. They all contain $C_0$ and are positive. Put
$$
 S=[a_0,L-1]\cup[R+1,b_0],\qquad
 Q=\{\{u,v\}:a_0\le u<L,\ R<v\le b_0,\ [u+1,v-1]\text{ contains some member of }I\}.
$$
Use $Q'=Q\cap P(F)$ for the reserved pairs. They forbid their rooted triples by disjointness. The points of $S$ lie in $U$, belong to some interval avoider, and are disjoint from $X$ by privacy. If there are no interval avoiders set $S=Q'= \varnothing$.

The points in $S\cup X$ lying in $V$ already count in $U\cap V$. For each $x\in(S\cup X)\setminus V$, choose the shadow pair $\{x,y\}$ for a fixed $y\in C_0$. These pairs are distinct because $S\cup X$ is disjoint from $C_0$. They are in the shadow because each $x$ is in some avoider and every avoider contains $y$. They lie outside the rooted shadow and outside $Q'$, whose two endpoints lie outside $[L,R]$ when it is nonempty. They give one extra forbidden rooted-triple slot for each such $x$.

Call a rooted non-AP of size at least four exceptional if all its defective pairs lie in $Q'$. For an exceptional $A$, choose one $\{u,v\}$ of minimum gap. Let $w$ be the first point of $A$ strictly between $u,v$, which exists since $A$ meets an actual interval inside $[u+1,v-1]$. The hull of $\{0,u,w\}$ lies in $A$, since a defective pair $\{u,w\}$ would have a smaller gap. Its step is $w-u$ by consecutiveness. If $[u,v]$ were an actual avoider, $A\cap[u,v]$ would be an AP starting with $u,w$ and ending at $v$. Together with the hull just found, it would contain the hull of $\{0,u,v\}$. Thus $[u,v]$ is a missing interval in the endpoint box $[a_0,L]\times[R,b_0]$. This assignment is injective by privacy and each assigned interval's endpoints lie in $Q'$.

Let $z$ be the number of exceptional members and $Z$ the set of missing intervals just assigned. Then
$$
 |I|+z\le |Q'|+|S|+1 .
 \tag{2}
$$
Here is a count that uses only shadow pairs. Group the intervals in $I\cup Z$ by endpoint sum $a+b$. Within one group the intervals in the box form a chain, successive positions expanding by one on each side. If there is an actual interval in the group, every chain position strictly after the smallest actual interval and up to the largest actual interval corresponds to a pair in $Q'$. Its interior contains the smallest actual interval, and its endpoints lie in the largest. In this segment and its smallest position, at most one more interval of $I\cup Z$ than reserved pairs can occur. Every assigned interval outside that segment has its own endpoints in $Q'$. A group with no actual interval is paid in full by the assigned pairs. There are at most $(L-a_0)+(b_0-R)+1=|S|+1$ possible sums, and the pairs counted in different groups are distinct. This proves (2).

## Capacity and cancellation

On a line with $Q'\cap P_d\ne\varnothing$, put $t=\lfloor(h-1)/d\rfloor$, and let $l,M$ be the attained left and right extents in units of $d$. The existence of a positive interval avoider of size at least $n-h$ gives $\lambda\le h-1$, $L\le h$, and $R\ge n-h$. Each reserved pair has $v-u\ge n-h+1$, $v\le n-1$, $u<L$, and $v>R$. Hence $t\ge1$, $l\le t$, and $Md\ge v>n-h$, which gives $M>7t/3$. Indeed $3v\ge 3(n-h+1)\ge7h+1>7td$. For $u=jd$, there are at most $t-j+1$ possible multiples $v$, so $|Q'\cap P_d|\le t(t+1)/2$.

If $l\le1$, assign each positive one-sided line interval with right extent $r\ge3$ to the consecutive pair $\{r-1,r\}$ in scaled coordinates, and each mixed interval with left extent one and $r\ge2$ to $\{-1,r\}$. There are no negative one-sided intervals of size four with $l\le1$. These assignments are primitive, bad and distinct. A consecutive positive pair cannot be reserved, because its interior then contains an actual interval avoider and would contain no point of any rooted AP of step $d$. The mixed pairs are outside $Q'$ as well.

For $l\ge2$, let $\Phi(k)=\sum_{j\le k}\varphi(j)$, $E(k)=\Phi(k)-k$, and $J(l,M)$ count noncoprime pairs in $[l]\times[M]$. As in the [defect-one proof](NearStar.md#an-independent-defect-one-proof), downward closure gives $D_d-p_d\le J(l,M)-E(l)-E(M)$. For $2\le l\le t,\ 7t<3M$ the capacity inequality is
$$
 J(l,M)-E(l)-E(M)+t(t+1)/2\le0.
 \tag{3}
$$
The common-prime sieve gives $J(l,M)\le (83/180)lM$, since the multiples of each prime $q$ contribute at most $lM/q^2$. Also $J(m,m)=m^2+1-2\Phi(m)$ for $m\ge1$, so $\Phi(m)\ge97m^2/360+1/2$. With these bounds the left side of (3) is at most
$$
 (83/180)lM-(97/360)(l^2+M^2)+l+M-1+t(t+1)/2 .
$$
The polynomial increases in $l\le t$ for $M\ge7t/3$, then decreases in $M\ge7t/3$ for $t\ge2$. At $l=t,\ M=7t/3$ it is $-13t^2/81+23t/6-1<0$ for $t\ge24$. If $t\le23,\ M\ge55$, increase $t$ to 23 after setting $l=t$ and decrease $M$ to 55. The result is still negative. Over the remaining 4,306 integer cases the exact maximum is zero, only at $(2,2,5)$ and $(2,2,6)$. This checks (3). Both cases therefore give $D_d+|Q'\cap P_d|\le p_d$.

Count forbidden rooted triples via the chosen private pairs of the nonexceptional members, $Q'$, the unreserved $P_d$, the good pairs for positive lines, and the exterior pairs for $S\cup X$. They are disjoint. The capacity inequality pays for all affected APs, and the other lines each have surplus at most one, paid by the good pairs. Hence
$$
 |F_c|\le |P(F)|-|U\cap V|-|Q'|-|(S\cup X)\setminus V|+z .
$$
If $I$ is empty, $z=0$ and $|G|=|X|$, so even $|F|\le |P(F)|$. Otherwise $|G|=|I|+|X|$, and adding (2) proves the claim. The contrapositive follows by taking the actual maximum deficit $h$ for each centre.

## A threshold-free interval regime

Suppose at least three avoiders have a common point and every pairwise avoider intersection is an interval. Their common core is then an interval, and the good-pair and private-point arguments above apply without any deficit bound. If there are at most three interval avoiders, the shadow bound holds. For a proof, use no reserved pairs. Let $S$ be the interval fringe as above, or the empty set if there is no interval avoider, and pay for $S\cup X$ with omitted points or exterior pairs. All rooted non-APs can use arbitrary private defective pairs. This gives $|F_c|\le |P(F)|-|S|-|X|$. The number of interval avoiders is at most $|S|+1$ when it is at most three: with fringe size zero the endpoints are fixed, and with fringe size one there are at most two choices. Fringes of size at least two pay for all three. Adding the avoiders proves the bound. The same argument applies whenever $|I|\le |S|+1$.

In particular, if the family has the two pair members $\{c,a\}$ and $\{c,a+1\}$, all avoiders of $c$ contain $a$ and $a+1$. Their pairwise AP intersections are intervals. A counterexample with these pair members therefore needs at least four interval avoiders of $c$, irrespective of their sizes.
