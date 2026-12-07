# The near-star bound and eventual equality

Use the definitions in [Stability](Stability.md). Translate a chosen centre $c$ to zero, so the ground interval is $[-\lambda,\rho]$. Let $G=F\setminus F_c$ be nonempty, and let $U$ be the set of nonzero points omitted by at least one member of $G$. Intervals below are integer intervals.

## An independent defect-one proof

For a family of distinct intervals $[-l,r]$ with $l,r\ge0$ and $l+r\ge3$, let $D$ be the number of intervals and $P$ the number of covered unordered pairs $\{u,v\}$ of distinct nonzero coordinates such that $\gcd(|u|,|v|)=1$ and $\{0,u,v\}$ is not an AP. Then
$$
 D-P\le1,\qquad D-P\le0\text{ if the attained left or right extent is at most one}.
 \tag{1}
$$

If every interval has $\min(l,r)\le1$, assign negative one-sided intervals to $\{-1,-l\}$, positive one-sided intervals to $\{1,r\}$, mixed intervals with $l=1$ to $\{-1,r\}$, and those with $r=1$ to $\{-l,1\}$. The size restriction prevents the mixed rules from overlapping. All assigned pairs are covered, primitive, bad, and distinct. This proves the thin case and applies whenever no interval contains $[-2,2]$.

For the general case, close the interval family under shrinking with $l+r\ge3$. This increases $D$, preserves $P$, and preserves the attained extents $a=\max l$, $b=\max r$. Assume $a,b\ge2$. The left-only and right-only demand cells number $a-2,b-2$. The corresponding same-sign supplies are $\Phi(a)-2,\Phi(b)-2$, where $\Phi(m)=\sum_{j=1}^m\varphi(j)$. Indeed every positive primitive pair $1\le i<j\le b$ is covered by the interval attaining $b$, and the sole such pair giving an AP with zero is $\{1,2\}$. There are $\varphi(j)$ choices for $i$ at $j\ge2$, and reflection counts the other sign.

Among mixed cells with $l,r>0$, each demand cell with $\gcd(l,r)=1$ supplies a distinct pair $\{-l,r\}$. It is bad since the only primitive mixed pair giving an AP corresponds to $(1,1)$, which is excluded by $l+r\ge3$. By closure, each covered mixed primitive bad pair arises in this way. The remaining mixed demand is at most $J(a,b)$, the number of ordered noncoprime pairs in $[a]\times[b]$, using $[m]=\{1,\ldots,m\}$.

Put $E(m)=\Phi(m)-m$. The inequality
$$
 2J(a,b)\le J(a,a)+J(b,b)
$$
follows for $a\le b$ by partitioning $[b]^2$ into the two squares on $[a]$ and $[b]\setminus[a]$ and the two equal cross rectangles. Also $J(m,m)=m^2+1-2\Phi(m)$ by counting coprime off-diagonal pairs in both orientations and adding $(1,1)$. We prove $4\Phi(m)\ge m^2+2m$ for $m\ge2$. It follows that $J(m,m)\le 2E(m)+1$, so $D-P\le J(a,b)-E(a)-E(b)\le1$.

For the totient bound, every common prime divisor is two, three, or an integer $j\ge5$ coprime to six. A union bound gives
$$
 J(m,m)\le m^2\left(\frac14+\frac19+\sum_{\substack{j\ge5\\\gcd(j,6)=1}}j^{-2}\right)
 <\frac{83}{180}m^2 .
$$
For the strict inequality, remove the terms $j=5,7$. The remaining indices lie in the progressions starting at 11 and 13 with step six. Use
$1/j^2<1/((j-3)(j+3))=(1/(j-3)-1/(j+3))/6$
and telescope. The sum is bounded by $1/25+1/49+(1/8+1/10)/6<1/10$. For $m\ge26$ this gives $J(m,m)\le m^2/2-m+1$, hence the totient bound. For $m=2,\ldots,25$ the successive values of $\Phi(m)$ are
$$
2,4,6,10,12,18,22,28,32,42,46,58,64,72,80,96,102,120,128,140,150,172,180,200 .
$$
These 24 checks give $4\Phi(m)\ge m^2+2m$ on the residual range. This establishes (1) independently of the staircase program. [Yang, Lemma 3.3 and §4](https://arxiv.org/pdf/2607.23004v1)

## Counting the rooted members

For each step $d$, let $D_d$ count rooted AP members of size at least four, and $P_d$ be the bad pairs they cover whose absolute gcd is $d$. Write $p_d=|P_d|$ and call $d$ positive if $D_d-p_d=1$. Equation (1) applies after dividing by $d$. Let $p$ count the positive lines.

Every positive line has all three actual members
$$
 W_d^-=\{-2d,-d,0,d\},\quad W_d^+=\{-d,0,d,2d\},\quad
 W_d=\{-2d,-d,0,d,2d\}.
$$
Indeed, if $W_d^-$ is not covered, every mixed interval has left extent one in units of $d$, so the thin-case assignment gives $D_d\le p_d$. Reflect for $W_d^+$. If $W_d$ is not covered, the thin-case assignment applies again. Once any of these windows is covered, adding it to the abstract interval family would increase the defect with no new supply. Equation (1) forces it to be a member.

The singleton $\{0\}$ is forbidden by any avoider, and each $u\in U$ forbids the rooted pair $\{0,u\}$. Each rooted non-AP member of size at least four has a defective pair through zero by the consecutive-gap lemma. Distinct members give distinct private pairs, and none belongs to any $P_d$ because the triple would then lie in a different AP member. Every such private pair or pair in a $P_d$ forbids its rooted triple, since that triple would be a non-AP intersection with a larger member. With $Z$ the number of these non-APs, the count is
$$
 |F_c|\le n-1-|U|+\binom{n-1}2-Z-\sum_d p_d +Z+\sum_d D_d
 \le \binom n2-|U|+p .
 \tag{2}
$$

### Up to three avoiders

The three-element subsets of $W_d\setminus\{0\}$ and its full four-element set are all non-APs. Thus each positive window forces any $B\in G$ to omit at least two of its nonzero points. Put $m_j=|\{-j,j\}\setminus B|$ at the distances in the windows. The graph with edges $d,2d$ for positive $d$ consists of finite paths, since each distance has at most one predecessor and one successor under doubling. On a path of $k$ edges,
$$
 2\sum_{i=0}^k m_{j_i}-m_{j_0}-m_{j_k}\ge 2k
$$
by adding the edge inequalities. Every avoider therefore omits at least $p$ nonzero points. Equality requires no omissions off the paths, zero endpoint counts and equality on every edge. The alternating counts $0,2,0,\ldots,2,0$ on every path specify a unique omission set if equality is possible. If $|U|=p$, there is at most one avoider. If $|U|=p+1$, there are at most two, since the only possible larger omission set is all of $U$. Thus $|U|-p\ge |G|-1$ for $1\le|G|\le3$. Equation (2) proves $|F|\le\binom n2+1$ in this range for every $n$.

### Avoiders with a shared point and disjoint petals

There is also a bound for any $n$ when the avoiders have the form $B_i=\{v\}\cup S_i$, where the $S_i$ are nonempty and disjoint. For $r=|G|\ge4$, the nonzero part of $W_d^-$ has three points. If it misses $v$, it cannot meet all $r$ disjoint petals. Thus $v\in W_d^-$, and the same holds for $W_d^+$. This forces $v\in\{-d,d\}$, so $p\le1$. Since the common intersection of the avoiders is $\{v\}$, $|U|=n-2$, and the disjoint nonempty petals imply $r\le n-2$. Then (2) again gives the bound. The preceding argument for at most three avoiders covers small $r$. In particular, if all avoiders are pairs, they form such a family or have at most three members. Two intersecting pairs $\{v,a\},\{v,b\}$ allow only $\{a,b\}$ as a pair avoiding $v$, and if it occurs no fourth pair is possible.

## Many nearly full avoiders

**Near-star theorem.** Suppose every member of $G$ has at least $n-h$ points, where $h\ge1$ and $n\ge6h$. Then $|F|\le\binom n2+1$.

Use the small-$|G|$ result if $|G|\le3$. Otherwise the intersection of two avoiders has at least $n-2h>\lceil n/2\rceil$ points, so it is an interval. Each such intersection contains $[2h+1,n-2h]$ in original coordinates. Hence the total intersection $C_0$ of the avoiders is a nonempty interval. Reflect if necessary so $C_0$ is positive. This gives $\lambda\le2h-1$. For $B\in G$ let $J_B$ be its maximal interval containing $C_0$. Each pairwise intersection with $B$ is inside $J_B$ and its size gives $\max J_B\ge n-2h>\lambda$. Any point in $B\setminus J_B$ is private among the avoiders, since a pairwise intersection containing such a point and $C_0$ would extend $J_B$. Choose one such point from each noninterval avoider, forming $X_0\subseteq U$.

If all avoiders are nonintervals, $W_d^-$ forces $d$ to be in at least two avoiders, since each of its two negative points is private. Assign the line to $-d$ unless that point belongs to $X_0$. If it does, let $B$ be its owner. If $d$ belonged to $B$, sharing would give $d\in J_B$, and $2d\le\lambda\le\max J_B$ would give $2d\in J_B$. Then $W_d^+\cap B=\{-d,d,2d\}$ is not an AP. Thus $d\notin B$, and assign the line to $d$ instead. Each assignment is in $U\setminus X_0$, and distances distinguish the assigned points. Thus $|U|\ge|G|+p$, so (2) suffices.

Suppose the interval avoiders $P_0$ are nonempty, and write $a_0,L$ for their smallest and largest left endpoints, $R,b_0$ for their smallest and largest right endpoints. All are positive and contain $C_0$, so $L\le R$. Put
$$
 S_0=[a_0,L-1]\cup[R+1,b_0],\qquad
 Q_0=\{\{a-1,b+1\}:[a,b]\in P_0,\ a>a_0,\ b<b_0\}.
$$
The points of $S_0$ lie in $U$. Each reserved pair in $Q_0$ has $0<u<L\le R<v\le\rho$ and forbids its rooted triple, since that triple misses $[u+1,v-1]$. The interior intervals correspond bijectively to $Q_0$. The other intervals occupy at most $|S_0|+1$ slots, because the $a=a_0$ and $b=b_0$ endpoint lists overlap in the slot $(a_0,b_0)$. Hence
$$
 |G|\le |Q_0|+|S_0|+|X_0|+1 .
 \tag{3}
$$
Private points in $X_0$ cannot lie in $S_0$ because the interval avoiders cover $[a_0,b_0]$. The window $W_d^-$ must meet every interval avoider at $d$, so $d\in[L,R]$. Assign the line $-d$ unless it belongs to $X_0$. In that case its noninterval owner $B$ must omit $d$, by the same $W_d^+$ argument. If $B$ contains $d$, it shares it with an interval avoider and hence has $d,2d\in J_B$. Assign $d$ in this case. These distinct assignments lie in $U\setminus(S_0\cup X_0)$. Therefore
$$
 |U|\ge |S_0|+|X_0|+p .
 \tag{4}
$$

### Distinct resources for the reserved pairs

An interval avoider occupies at least $n-h$ positive coordinates. This implies $\lambda\le h-1$, $L\le h$ and $R\ge n-h$, so $R\ge5L$.

First, each rooted non-AP member $A$ of size at least four has a defective pair outside $Q_0$. Suppose every defective pair of $A$ lies in $Q_0$ and choose one $\{u,v\}$. If $A$ misses $[L,R]$, take its largest positive point $u'<L$ and smallest point $v'>R$. The hull through $0,u',v'$ contains the missing point $u'+\gcd(u',v')$ strictly between $u',v'$, since $2u'<R<v'$. Thus $\{u',v'\}$ is defective and belongs to $Q_0$. Its associated interval $[u'+1,v'-1]$ misses $A$, a contradiction.

Take $w\in A\cap[L,R]$ and let $d_0\le u$ be the least positive point of $A$. For every $y\in A$ with $d_0<y\le R$, the pair $\{d_0,y\}$ is outside $Q_0$. Its hull lies in $A$, so its step is $d_0$ by minimality, and it fills the progression up to $y$. Thus $A\cap[0,R]$ is an initial progression of step $d_0$. Also $\{w,v\}$ is outside $Q_0$, so its hull includes all multiples of $f=\gcd(w,v)$ through $v$. In particular $f\le R$, $d_0\mid f$, and $d_0\mid v$. The largest multiple of $f$ at most $R$ is at least $R/2$. When $f>R/2$ the multiple $f$ suffices, and otherwise the last multiple exceeds $R-f$. Let $m_0$ be that largest multiple. The initial progression contains $m_0$ and $m_0-d_0$, which both lie in $[L,R]$ because $m_0\ge R/2\ge 2L$ and $d_0<L$. An interval avoider ending at $b_0$ contains these two points and $v$. Its intersection with $A$ is an AP with a step dividing $d_0$ and has no intervening point between the two consecutive $d_0$-multiples. Its step is therefore $d_0$. Together with $A\cap[0,R]$ this fills all multiples of $d_0$ through $v$, including the hull of $\{0,u,v\}$ since $d_0\mid u,v$. This is a contradiction.

Second, every $d$ with $Q_0\cap P_d\ne\varnothing$ satisfies $D_d+|Q_0\cap P_d|\le p_d$. Put $t=\lfloor(h-1)/d\rfloor$, and let $M$ be the maximum right extent in units of $d$ of APs counted by $D_d$. A reserved pair on the line has $u<L\le h$ and $v>R\ge5h$, so $t\ge1$ and $M\ge5t+1$. The maximum left extent is at most $t$ in units of $d$. There are at most $(t+1)(M+1)-5$ possible demand cells, removing three invalid cells at left extent zero and two at left extent one. For $u=jd$ with $1\le j\le t$, the bounds $v-u\ge n-h+1$ and $v\le n-1$ leave at most $h-jd-1$ integers, hence at most $t-j+1$ multiples of $d$. Summing over $j$ gives
$$
 D_d+|Q_0\cap P_d|\le (t+1)(M+1+t/2)-5 .
$$
The AP attaining $M$ covers every primitive positive bad pair in $[M]$, so $p_d\ge\Phi(M)-2\ge(M^2+2M)/4-2$. The difference between this lower bound and the upper bound, multiplied by four, increases with $M\ge5t+1$. At $M=5t+1$ it equals $(t-1)(3t-7)$, which is nonnegative for $t=1$ or $t\ge3$. For $t=2$ it is positive at $M=12$, leaving just $t=2,M=11$. There $\Phi(11)-2=40$ and the demand bound is $34$.

Choose each private defective pair outside $Q_0$. These pairs, $Q_0$, and the pairs in $\bigcup_d(P_d\setminus Q_0)$ are disjoint resources forbidding rooted triples. On a line meeting $Q_0$, the capacity inequality pays for every rooted AP even after reserving those pairs. Use (1) on other lines, allowing at most one surplus per positive line. The count in (2) becomes $|F_c|\le\binom n2-|U|-|Q_0|+p$. Adding (3) and applying (4) proves the near-star theorem.

## Eventual equality

For every $n\ge3$, the two- and three-element sets containing $1$, together with $[2,n]$, form an admissible family with empty total intersection. The rooted sets intersect one another and $[2,n]$ in one or two points. Their total count is $(n-1)+\binom{n-1}2+1=\binom n2+1$.

Apply the [stability theorem](Stability.md) to an extremal nonstarred family. For the resulting centre, $h=\max_{B\in G}(n-|B|)=O(\sqrt n(1+\log n))=o(n)$, so $n\ge6h$ for all sufficiently large $n$. The near-star theorem yields the matching upper bound. Hence
$$
 \boxed{t_{\mathrm{ns}}(n)=\binom n2+1\qquad\text{for all sufficiently large }n.}
$$
This route uses the published Simonovits–Sós theorem and the classical Basel sum, and leaves the threshold implicit. The [elementary stability argument](InducedPaths/CentreSelection.md) supplies an alternative route with the explicit threshold $2^{112}$ and no Simonovits–Sós input. Lean has yet to check the full theorem.


## Unrestricted consequence

For a starred family the count behind (2) includes the singleton and all $n-1$ possible rooted pairs. By (1), a line can be positive only if $2d\le\min(\lambda,\rho)$. Consequently the starred maximum is at most $\binom n2+1+\lfloor(n-1)/4\rfloor$. For equality choose a central root, use all rooted sets of sizes one to three, and for every $d$ with $2d\le\min(\lambda,\rho)$ add the three windows $W_d^-,W_d^+,W_d$ and remove the two triples through zero given by $\{-2d,d\}$ and $\{-d,2d\}$. These are exactly the non-AP triples through zero contained in the windows. The windows themselves intersect in APs because they are congruence classes restricted to intervals and they share zero. Each $d$ adds one to the count. This recovers Szabó's construction and the starred bound of Yang's Theorem 1.4. For all sufficiently large $n$ the resulting starred value exceeds the nonstarred value. Thus the unrestricted maximum is eventually $\binom n2+1+\lfloor(n-1)/4\rfloor$, and every extremal family in that range is starred. [Szabó, §5](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf) · [Yang, Theorem 1.4](https://arxiv.org/pdf/2607.23004v1)
