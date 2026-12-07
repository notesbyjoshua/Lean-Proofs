# Stability of large admissible families

Let $[n]=\{1,\ldots,n\}$. An admissible family consists of distinct nonempty subsets of $[n]$ with nonempty arithmetic-progression (AP) pairwise intersections. Singletons and pairs count as APs. Write $F_c$ for the members containing $c$, and put $E_n=n(1+\log n)^2$.

**Theorem.** For all sufficiently large $n$, if $F$ is admissible, has empty total intersection, and has at least $\binom n2$ members, there is a $c$ such that every member $B$ avoiding $c$ satisfies $n-|B|=O(\sqrt{E_n})$, with an absolute constant.

The proof uses Simonovits–Sós, Theorem 4, as a published input. The mixed-family estimates below adapt Szabó's §4 using defective triples and give uniform errors of $O(E_n)$. [Simonovits–Sós, pp. 365–370](https://real.mtak.hu/110468/1/simonovits1981.pdf) · [Szabó, pp. 12–20](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf)

The [elementary centre-selection proof](InducedPaths/CentreSelection.md) replaces that input and supplies numerical errors for the mixed counts below.

## Defective triples

The hull of a triple is the progression between its extremes with step the gcd of all differences. An AP containing the triple has a step dividing that gcd and contains the hull. A triple $T\subseteq A$ is defective if its hull is not contained in $A$. A defective triple is private to $A$, since a second occurrence would put its hull in the intersection.

For consecutive points $u<v$ of a non-AP $A$, some $\{u,v,z\}\subseteq A$ is defective. If all such hulls were in $A$, their steps would equal $v-u$, since a smaller gcd would put a point between $u$ and $v$. Every point would be congruent to $u$ modulo $v-u$, and the hulls with the extreme points of $A$ would fill this progression. For $c\in A$, using a consecutive pair incident to $c$ supplies a defective triple through $c$.

For $D\ge1$ and $|A|=s$, at least $s-1-\lfloor(n-s)/D\rfloor$ consecutive gaps have length at most $D$. Each larger gap spends at least $D$ of the total gap length in excess of $s-1$. A gap of length $d$ and a third point outside it can be chosen in $(n-d)(n-d-1)$ ways. By privacy each such marked triple serves at most once. For fixed $\alpha>0$, take any integer $D>2/\alpha$. The number of possible marked triples is $O_\alpha(n^2)$, and each non-AP of size at least $\alpha n$ supplies $\Omega_\alpha(n)$ of them. There are therefore $O_\alpha(n)$ such members.

**Hitting-set estimate.** Suppose $S$ consists of non-AP members containing $c$, and $P_*\subseteq[n]\setminus\{c\}$ meets every member of $S$. All but at most $2nH_n^2+4nH_n$ members of $S$ have a defective triple through $c$ with another point in $P_*$, where $H_n=\sum_{j\le n}1/j$.

For an exception $A$, translate $c$ to zero and choose $b\in A\cap P_*$, reflecting to make $b>0$. All hulls of triples $\{0,b,z\}$ lie in $A$. If $A\cap[0,b]$ is an AP of step $d$, then $\gcd(b,|z|)\in A\cap[0,b]$ for $z\ne 0,b$, so $d\mid z$ for every $z\in A$. Some triple $\{0,d,z\}$ must be defective, because otherwise its hulls, together with $\{0,d\}$, fill the whole progression of step $d$ between the extreme points of $A$. After undoing the reflection there are at most $4\sum_{d\le n}\lfloor n/d\rfloor\le4nH_n$ such triples, including all sign choices.

Otherwise let $\mathcal D=\{d\mid b:[0,b]\cap d\mathbb Z\subseteq A\}$. The progressions indexed by $\mathcal D$ cover $A\cap[0,b]$ because $d=\gcd(b,z)$ covers each interior point $z$, and $b\in\mathcal D$ covers the endpoints. If $\mathcal D$ were gcd-closed, this union would equal the progression with step $\gcd(\mathcal D)$. Hence $d_1,d_2\in\mathcal D$ have $g=\gcd(d_1,d_2)\notin\mathcal D$. If $g$ were in $A$, its hull with $0,b$ would give $g\in\mathcal D$. Thus $\{0,d_1,d_2\}$ is defective. Writing $d_1=gu,d_2=gv$ gives $guv=\operatorname{lcm}(d_1,d_2)\le b\le n$. Including both orientations, the global count is at most $2\sum_{u,v\le n}\lfloor n/(uv)\rfloor\le2nH_n^2$. Privacy turns both counts into bounds on the members.

## Uniform counts for AP endpoints and gcds

APs of a given step $d$ in an admissible family share a residue class and are pairwise intersecting intervals within that residue class. They therefore share a point. The number of intervals containing a given point on an $m$-point line is at most $(m+1)^2/4$. Since $m\le n/d+1$, the AP count is at most $n^2/(4d^2)+O(n/d+1)$ at step $d$, and at most $\pi^2n^2/24+O(n\log n)$ in total. With endpoints prescribed to lie in disjoint intervals $I,J$, the count is at most $|I||J|/d^2+O(n/d+1)$. A rooted AP of step $d$ and a selected defective pair cannot occupy the same endpoint slot in the grid of multiples of $d$ relative to $c$, since the AP would contain the triple. These bounds give the required instances of Szabó's Lemma 2.3 and Corollaries 2.4 and 3.3. [Szabó, pp. 6–7 and 9–10](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf)

On nonzero coordinates relative to $c$, let $I,J$ each be a union of at most two intervals. The number of ordered pairs with absolute gcd $d$ in $I\times J$ is
$$
 \frac{6|I||J|}{\pi^2 d^2}
 +O\!\left(\frac nd(1+\log(n/d))+1\right).
 \tag{1}
$$
To see this, count the multiples of $dk$ in each interval union as $|I|/(dk)+O(1)$ and $|J|/(dk)+O(1)$. Multiply the counts and sum against $\mu(k)$ by Möbius inversion, up to $\lfloor(n-1)/d\rfloor$. The cross errors are harmonic sums. Extending the main term to infinity costs $O(n/d+1)$. The coefficient is $\sum_k\mu(k)/k^2=1/\zeta(2)=6/\pi^2$, by multiplying the absolutely convergent series and using $\sum_{k\mid m}\mu(k)=\mathbf 1_{m=1}$. For unordered pairs of distinct points within one set, halve the ordered upper bound. The sum of the errors in (1) over $1\le d<n$ is $O(E_n)$. [Szabó, Lemma 3.4 and Corollary 3.5](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf)

## Choosing a centre

Let $S$ be the non-AP members of size at most $\lfloor n/20\rfloor$. The remaining non-APs number $O(n)$. If $S$ has empty total intersection, Simonovits–Sós, Theorem 4, gives $|S|\le n^2/20+O(n^{5/3}\log^3 n)$ by substituting $a=\lfloor n/20\rfloor$ in $an-\binom a2+O(n^{5/3}\log^3 n)$. All of its hypotheses hold for $S$. Since $1/20+\pi^2/24<1/2$, the AP count then contradicts $|F|\ge\binom n2$ for large $n$. The same AP count and the $O(n)$ bound exclude $S=\varnothing$. Choose $c\in\bigcap S$. Write $E$ for the AP members containing $c$ and $P$ for the AP members avoiding $c$. The union $S\cup E\cup P$ omits $O(n)$ members of $F$. There are no singleton members, since a singleton would force a common point. [Simonovits–Sós, Theorem 4](https://real.mtak.hu/110468/1/simonovits1981.pdf)

## One-sided avoiding progression

Suppose an avoider lies strictly on one side of $c$, reflecting to make that the right side. Put $L=\max_{A\in P}\min A$, $R=\min_{A\in P}\max A$, $q=L-c$, $r=R-L$, and $x=n-R$. Pairwise intersection gives $c<L\le R$. Keep avoiders attaining $L$ and $R$ as constraints throughout. Partition the ground set into $C=[1,c]$, $Q=(c,L]$, $J=(L,R]$, $X=(R,n]$.

Disregard APs with an endpoint at $c,L,R$, at cost $O(n\log n)$ by the fixed-endpoint bound $O(n/d+1)$ per step. Delete from $S$ any member with a defective triple through $c$ using $L$ or $R$, at cost $O(n)$ by privacy. All members of $S$ meet $[L,n]$. By the hitting-set estimate, all but $O(E_n)$ members admit a defective pair through $c$ with a point in $J\cup X$. Denote this subfamily by $H$. Choose one such pair for every member, giving first priority to pairs meeting $J$, then to pairs joining $C\cup Q$ to $X$, then to minimum gap. These are Szabó's priorities imposed on defective triples. A preferable triple is nondefective, which supplies exactly the hull-inclusion conclusion needed below. The chosen triples are private throughout $F$, so the deletion of hull-contained determining triples in Szabó's Lemma 3.2 drops out.

Write $H_{I,K}$ for selected pairs with points in $I,K$, and $H^d_{I,K}$ when their offset gcd is $d$. Apply analogous notation to AP endpoints and steps. The following six estimates verify the counting underlying Szabó's Theorem 4.1. [Szabó, pp. 12–18](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf)

1. **$H_{X,X}$ is empty.** A member in this class meets the avoider ending at $R$. Choose $z\ne c$ outside $X$ from the member with $|z-c|$ minimal. With either selected point in $X$, the triple through $c,z$ would be preferable if defective, so both hulls are contained in the member. Their steps equal $|z-c|$, since a smaller gcd would put a closer point between $c$ and $z$. The hull reaching the larger selected point contains the hull of the selected triple, a contradiction.

2. **$|P^1\cup H_{Q,X}|\le qx+O(n)$.** Write $i\in Q,p\in X$ for a selected pair. The restriction of its member to $[i,p]$ is either the pair itself or a non-AP. If it were an AP of at least three terms, let $a$ be the first member point in $X$, and $b$ the last in $Q\cup J$. The pair $\{b,a\}$ is preferable by the first priority if $b\in J$, and by its smaller gap otherwise. Thus its hull through $c$ lies in the member. Consecutiveness of $b,a$ forces the hull to have step $a-b$, the step of the restriction to $[i,p]$. This hull together with that restriction contains the hull through $c,i,p$, a contradiction.

   For each $i$, write $A_i$ for the pair-only class and $D_i$ for the non-AP restriction class. The step-one avoiders start in $Q$ and end in $X$. List their distinct starts $i_1<\cdots<i_k$. For $j\ge2$, let $\ell$ be the least right endpoint at start $i_j$, and $p_*$ the least right witness in $D_{i_j}$, or $n+1$ if the class is empty. An interval avoider starting at $i_j$ ends strictly before $p_*$, since otherwise its intersection with a corresponding $D_{i_j}$ member would restrict to a non-AP on $[i_j,p_*]$. A member of $A_{i_{j-1}}$ must have right witness at most $\ell$, or it misses $[i_j,\ell]$. The three counts for $A_{i_{j-1}}$, the avoiders starting at $i_j$, and $D_{i_j}$ are thus at most $\ell-R,\ p_*-\ell,\ n-p_*+1$, with sum $x+1$. Three end classes each cost at most $n$. At any start with no interval avoider the two witness classes together number at most $x$, by privacy. Sum to get the bound, also when $k=0$.

3. **$\sum_{d\ge2}|P^d\cup E^d_{C,X}|\le (\pi^2/6-1)Lx+O(n\log n)$.** Every retained avoider has endpoints in $[1,L]$ and $X$. Use the common residue-class endpoint estimate.

4. **$|H_{J,X}|\le rx$.** Count distinct pairs.

5. **$|E^1_{C,X}\cup H_{C,X}|\le cx+O(n)$.** Use distinct endpoint slots, since a rooted step-one AP at those endpoints would contain the triple.

6. **For step $d$**, let $R-s_d$ be the largest right endpoint of $E^d_{C,J}$, taking $s_d=r$ if the class is empty, and put $z_d=r-s_d$. Then
   $$
   |E^d_{C,J}\cup H^d_{C\cup Q\cup J,J}|
   \le \frac{c z_d}{d^2}
   +\frac{6}{\pi^2d^2}\left(s_d(L+r)-s_d^2/2\right)
   +O\!\left(\frac nd(1+\log(n/d))+1\right).
   $$
   Split $J$ into its first $z_d$ and last $s_d$ points. If $E^d_{C,J}$ is nonempty let $Y\subseteq C$ run from its smallest left endpoint to $c$, and write $y=|Y|$. On $Y$ times the first part, count APs and defective pairs by endpoint slots, at most $y z_d/d^2+O(n/d+1)$. On $C\setminus Y$ times that part use (1), with leading term $6(c-y)z_d/(\pi^2d^2)$. A defective pair cannot have both points to the right of $c$ and at most $R-s_d$, since the AP attaining that right endpoint contains both. The sum of the first two bounds is largest at $y=c$. Count pairs between the last $s_d$ points and their complement in $[1,R]$ by (1), and pairs within them by half of (1). If the AP class is empty only the last-part counts are needed.

These classes exhaust the retained members, since a rooted AP must reach $J\cup X$ to intersect the avoider attaining $L$ after the endpoint deletion. For $\alpha=\pi^2/6$, their sum gives
$$
 |F|\le\alpha x L+rx+
 \sum_{d<n}\frac{\alpha c(r-s_d)+s_d(L+r)-s_d^2/2}{\alpha d^2}
 +O(E_n).
$$
The numerator is nonnegative, so extend the sum to all $d\ge1$ with arbitrary $s_d\in[0,r]$ for the added indices. The weights sum to one. For each $s=s_d$, set $z=r-s,\ a=L,\ b=x+z$. Using $cz\le Lz$, $xz\le b^2/4$ and $a+b+s=n$, the weighted expression is bounded pointwise by
$$
 \alpha ab+b^2/4+s(a+b)+s^2/2
 =n^2/2-\left(a^2/2+b^2/4-(\alpha-1)ab\right).
$$
The bound $\pi<22/7$ follows by integrating $t^4(1-t)^4/(1+t^2)$ on $[0,1]$ to get $22/7-\pi>0$. Since $\alpha\le33/20$, subtracting $(a^2+b^2)/40$ from the parenthesized form leaves at least $[2(3a-2b)^2+(a-b)^2]/40$. Hence $L,n-R=O(\sqrt{E_n})$ from the size hypothesis. At step $d$, the original $P^d$ has at most $(L/d+1)((n-R+1)/d+1)$ endpoint choices. Summing gives $|P|=O(E_n)$.

## Straddling avoiding progressions

Suppose $P\ne\varnothing$ and each of its members straddles $c$. Fix $P_*\in P$ of step $k\ge2$, choose a defective pair meeting it for all but $O(E_n)$ members of $S$, and denote the selected family by $H$. Extend $P_*$ to its entire residue class for upper bounds.

If $k\ge3$, let the attained left and right extents of $E^1$ be $l,r'$, both zero if empty. Put $T=l+r'$ and $U=n-1-T$. A pair inside the window with both points on one side belongs to an AP attaining that side, so it cannot be defective. Each mixed endpoint slot is used by at most one AP or selected pair. One-sided APs number $O(n)$. The $T$ inside and $U$ outside nonzero coordinates have $T/k+O(1)$ and $U/k+O(1)$ points in the residue class. The inside–outside pairs meeting the class number $(2/k-1/k^2)TU+O(n)$ by inclusion-exclusion. The outside–outside pairs meeting the class number $(1/k-1/(2k^2))U^2+O(n)$, by subtracting the pairs of unmarked outside coordinates. We may count these even when their gcd is not one. Since $lr'\le T^2/4$, this gives
$$
 |E^1\cup H|\le T^2/4+(1/k-1/(2k^2))(n^2-T^2)+O(n).
$$
Its leading coefficient is at most $5/18$, the maximum of the coefficients of $T^2$ and $n^2-T^2$ when $k\ge3$. Add the AP count for steps $d\ge2$. This bounds $|F|$ by $(5/18+\pi^2/24-1/4)n^2+O(E_n)$, a strict quadratic deficit. This is the needed uniform version of Szabó's Theorem 4.2.

If all avoiders have step two, then $E^2$ is empty because the avoiders have parity opposite to $c$. Also $H^2$ is empty because every selected pair meets $P_*$. The AP count gives $|P|\le n^2/16+O(n)$. For each other $d$, let $T=l+r'$ for the attained extents of $E^d$ and $U=n-1-T$, with zero extents if empty. The same mixed-slot argument gives at most $T^2/(4d^2)+O(n/d+1)$ APs and gcd-$d$ pairs inside the window. Across the window and its exterior, and within the exterior, apply (1). Thus
$$
 |E^d\cup H^d|\le \frac{T^2}{4d^2}+\frac{6TU+3U^2}{\pi^2d^2}
     +O\!\left(\frac nd(1+\log(n/d))+1\right)
 \le \frac{3n^2}{\pi^2d^2}+O\!\left(\frac nd(1+\log(n/d))+1\right).
$$
Summing over $d\ne2$ gives a leading coefficient at most $1/2-3/(4\pi^2)+1/16<1/2$ for $|F|$, using $n^2/16$ for $P$. Both straddling cases contradict near-extremality for large $n$. [Szabó, Theorem 4.2 and Lemma 4.3](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf)

## Every avoider has small deficit

The preceding estimates give $|P|=O(E_n)$, also when $P$ is empty. At most $O(n)$ non-APs avoid $c$, so $|F_c|\ge n^2/2-O(E_n)$. Fix any avoider $B$, and choose defective pairs meeting $B$ for the rooted non-APs with at most $O(E_n)$ exceptions.

Let $M_d$ be the number of unordered pairs of distinct nonzero offsets of gcd $d$ in the whole ground interval. Thus $\sum_dM_d=\binom{n-1}2$. Scale by $d$ and write $T_d=l_d+r_d\le(n-1)/d$ for the sum of the attained extents of the rooted APs of step $d$. Their window has $T_d$ nonzero coordinates. At most $T_d/j$ of them are divisible by $j$. Thus the noncoprime ordered pairs number at most $T_d^2(1/4+\sum_{j\ge3,\ j\ \mathrm{odd}}j^{-2})=T_d^2(\pi^2/8-3/4)$. Remove at most two coprime diagonals and divide by two. At least $(7/8-\pi^2/16)T_d^2-1$ of the $M_d$ pairs are in the window. Only mixed-side pairs there can be defective. The selected pairs and mixed AP endpoints together use at most $l_d r_d$ inside slots, and the one-sided APs number at most $T_d$. This bounds the selected non-APs and the rooted APs on line $d$ by
$$
 M_d - \frac{10-\pi^2}{16}T_d^2+T_d+1 .
$$
Sum, restore the exceptional members, and use the lower bound on $|F_c|$ to get $\sum_d T_d^2=O(E_n)$. The rooted APs number at most $\sum_d(T_d^2/4+T_d)=O(E_n)$. There are consequently at least $\binom n2-O(E_n)$ rooted non-APs. With $q_B=n-1-|B|$, the selected pairs meeting $B$ number at most $\binom{n-1}2-\binom{q_B}2$. This implies $\binom{q_B}2=O(E_n)$. The constants are uniform in $B$, proving the theorem.
