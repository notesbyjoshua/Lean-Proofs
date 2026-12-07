# Elementary centre selection and an explicit eventual bound

Write $H_n=\sum_{j=1}^n 1/j$. All families below have nonempty arithmetic-progression intersections between distinct members. A defective triple is a triple in a member whose gcd hull is not contained in that member. Such a triple is private to its member. We use the elementary [hitting-set estimate](../Stability.md#defective-triples) with exception bound $E=2nH_n^2+4nH_n$.

## A count for large non-AP members

Let $s,h$ be positive integers with $L=s-1-2h>0$, $s\le n$. Put
$$
 D=\left\lceil\frac{2(n-1)}{s-1}\right\rceil.
$$
Then the number of non-AP members with at least $s$ points is at most
$$
 \frac{2Dn^2}{(s-1)(h+1)}
 +\frac{(2h+1)n^2 H_n}{L}
 +\frac{2hn^2}{L^2}. \tag{1}
$$

For consecutive points $u,u+d$ of a member $A$, extend their $d$-progression to the maximal contiguous portion of that lattice contained in $A$ and containing both. Write $R$ for this portion. Every $z\in A\setminus R$ gives a defective triple $\{u,u+d,z\}$. If $z$ is in a different residue, the smaller gcd step forces a point strictly inside the gap. If it is in the same residue, the hull would extend $R$.

First count members for which every such progression leaves at least $h+1$ points outside. At least $(s-1)/2$ consecutive gaps have width at most $D$, since all gap lengths add to at most $n-1$. Each such gap gives at least $h+1$ marked defective triples. At each width $d\le D$ there are at most $n^2$ choices for a marked gap and its third point. No marked triple can be used by two members, proving the first term of (1).

For each remaining non-AP member choose one progression $R_A$ with at most $h$ points of $A$ outside it. It has at least $s-h-1$ gaps along its selected lattice. At most $h$ of these have an intervening element of $A$, since their open interiors are disjoint and every intervening point is outside $R_A$. Thus at least $L$ of its gaps are consecutive in $A$, and every point of $A\setminus R_A$ is a defective witness at each of these gaps. There is at least one outside point because $A$ is a non-AP.

Fix a step $d$. For a fixed point $z$, at most $n/L$ members of this step have $z$ outside their selected progression, since they use disjoint sets of gaps of width $d$ with witness $z$. Within one fixed residue class, there are at most $n/d$ gaps of width $d$. Each member can choose an outside point and charge $L$ gaps marked by that point, giving at most $n^2/(Ld)$ members in that residue class.

Let $M$ be the number of members of this step, and let $b$ be the maximum residue-class count. There are at least $M(M-b)/2$ unordered pairs from different classes. Their core progressions are disjoint, so each pair meets at a point outside at least one of the two selected progressions. For a fixed member and one of its at most $h$ outside points $z$, at most $b+n/L$ members use $z$, consisting of at most $b$ using it inside their progression and at most $n/L$ using it outside. Consequently
$$
 M(M-b)/2\le Mh(b+n/L),\qquad
 M\le (2h+1)\frac{n^2}{Ld}+2h\frac nL.
$$
The longest possible step is at most $n/L$, since every selected progression contains at least $L+1$ terms. Summing the last bound yields the other terms of (1). This argument uses private marked triples and pairwise intersection. In particular, it does not assume two AP cores in the same residue meet.

## Choosing the centre

Let $s=\lceil n^{3/7}\rceil$, $h=\lfloor n^{2/7}\rfloor$, and let $S$ consist of the non-AP members of size less than $s$. For $n\ge 2^{112}$ we have $L\ge n^{3/7}/2$, $s-1\ge n^{3/7}/2$, and $D\le5n^{4/7}$. Hence (1) bounds the larger non-APs by $(28+6H_n)n^{13/7}$.

The AP count from the [progression cap](../ThreeAnchors.md#ap-catalogue-and-forbidden-combinations) is at most $5n^2/12+nH_n$ for sizes at least three. There are at most $n-1$ actual pair members in a pairwise intersecting family for $n\ge4$, and a nonstarred family has no singleton. Thus if $|F|\ge\binom n2$, and $n\ge2^{112}$, then
$$
 |S|\ge n^2/12-nH_n-3n/2-(28+6H_n)n^{13/7}>n^2/16. \tag{2}
$$
For this and the comparisons below, use $H_n\le1+\log n$. The functions $(1+\log n)^j/n^\alpha$ decrease on $[2^{112},\infty)$ for $j\le2$ and $\alpha\ge1/7$, by differentiation and $\log 2\ge1/2$. At the left endpoint, $1+\log n\le113$ and $n^{1/7}=65536$. In (2) the last error divided by $n^2$ is less than $0.011$, and the other two together are less than $0.001$.

If $S$ has empty total intersection, fix $A_0\in S$ and choose $B_c\in S$ missing $c$ for each $c\in A_0$. For rooted members of $S$ the set $B_c$ is a hitting set. Apart from at most $E$ exceptions, their private triples through $c$ can use a second point in $B_c$. There are at most $|B_c|(n-2)$ such triples available. Every member of $S$ meets $A_0$, so in this case
$$
 |S|\le s^2 n+sE\le4 n^{13/7}+12 H_n^2 n^{10/7}<n^2/16.
$$
This contradicts (2). Therefore there is a point $c$ common to all of $S$. Applying the same hitting-set estimate to $S$ and any avoider $B$ of that point gives $|S|\le |B|(n-2)+E$. If $|B|\le n/20$ this is less than $n^2/16$ at the stated threshold. Thus **every avoider has more than $n/20$ points**, and in particular the point $c$ satisfies the centre-selection conclusion required in the earlier stability proof.

The powers in (1) give an asymptotic route without an explicit threshold as well. The larger non-APs number $O(n^{13/7}(1+\log n))$, and the no-common-centre count for the small ones is $O(n^{13/7})$. This bypasses the square-root barrier of the first marked-gap count and the specialized centre-selection input.

## Numerical concentration after finding the centre

Suppose $n\ge2^{112}$, $F$ is nonstarred and $|F|\ge\binom n2+2$. Fix the centre just proved to exist. Every avoider has more than $n/20$ points. A non-AP member of that size has at least $n/40$ consecutive gaps of width at most 80, since the larger gaps have total length at most $n-1$. Private marking gives at most $3200n$ such members. Discard the non-AP avoiders at that cost. Let $P$ be all the AP avoiders, $E_c$ the rooted APs, and $S_c$ the rooted non-APs. The explicit bounds below refine the [written mixed estimates](../Stability.md#one-sided-avoiding-progression), which adapt the cases in Szabó's Theorems 4.1–4.2 and Lemma 4.3. [Szabó's original paper](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf)

For the gcd estimates on two sets of offsets $I,J$, each the union of at most two integer intervals excluding zero, the error in the ordered gcd-$d$ count is at most $12H_n n/d$. Indeed, for a divisor multiplier $k$ the two counts of multiples of $dk$ differ from $|I|/(dk),|J|/(dk)$ by at most two each. The product differs by at most $4n/(dk)+4$. Möbius inversion sums this up to $m=\lfloor(n-1)/d\rfloor\ge1$. The infinite main-term tail has absolute value at most $(n/d)^2/m\le4n/d$. The coefficient of the resulting main term is $1/\alpha$, where $\alpha=\sum_{k\ge1}k^{-2}$. This follows by multiplying the absolutely convergent series and using the divisor sum for $\mu$. The integral test gives $\alpha<\sum_{k=1}^{10}k^{-2}+1/10=2095337/1270080<33/20$. An AP endpoint count on disjoint pieces has additive error at most $n/d+1\le2n/d$.

### An AP avoider on one side

Use the notation $C,Q,J,X,L,R,q,r,x,z_d,s_d$ and the six classes in the linked [one-sided proof](../Stability.md#one-sided-avoiding-progression). Here $r=R-L$ is an interval length, rather than the number of avoiders. Their leading counts and explicit errors are as follows.

| Class | Leading count | Error |
| --- | --- | --- |
| Selected pairs on $X\times X$ | $0$ | $0$ |
| Step-one avoiders and selected pairs on $Q\times X$ | $qx$ | At most $4n$ |
| Other avoiders and their rooted endpoint class on $C\times X$ | $(\alpha-1)Lx$ | At most $2nH_n$ |
| Selected pairs on $J\times X$ | $rx$ | $0$ |
| Step-one rooted APs and selected pairs on $C\times X$ | $cx$ | $0$ |
| Rooted endpoint and selected-pair classes ending in $J$, step $d$ | $cz_d/d^2+(s_d(L+r)-s_d^2/2)/(\alpha d^2)$ | At most $(2+36H_n)n/d$ |

For the second row, the start-point comparison costs at most $x+1$ in each paired list and at most $n$ for each of the three unpaired lists. The last row uses one endpoint count and at most three gcd counts. In addition to the $3200n$ non-AP avoiders, at most $12nH_n$ APs have an endpoint at one of $c,L,R$, at most $2n$ members use a defective triple through $c$ with $L$ or $R$, and at most $2nH_n^2+4nH_n$ members fail the hitting-set assignment. Thus the total error after summing the table is at most $4000nH_n^2$.

As in the stated pointwise inequality of the [one-sided proof](../Stability.md#one-sided-avoiding-progression), write $a=L$ and $b=x+r-s_d$. The leading expression for each step, with weights $1/(\alpha d^2)$ summing to one, is at most $n^2/2-(a^2+b^2)/40$. As $b\ge x$, comparing with $|F|\ge\binom n2$ gives $L^2+x^2\le160040 nH_n^2$. Counting the original AP avoiders by their endpoints therefore gives
$$
 |P|\le\alpha L(x+1)+(L+x+1)H_n+n\le321000 nH_n^2.
$$
Indeed $L(x+1)\le L^2+x^2+1$ and $L+x+1\le n+1$. Adding the non-AP avoiders gives at most $325000 nH_n^2$ avoiders in all.

### All AP avoiders straddle

Use the [straddling proof](../Stability.md#straddling-avoiding-progressions), keeping the same $3200n$ discarded avoiders and the hitting-set exceptions $E$. If some AP avoider has step $k\ge3$, mark its residue class. In the step-one window with $T$ nonzero offsets, and its exterior of size $U=n-1-T$, the inside and outside marked counts differ from $T/k,U/k$ by at most two each. The number of cross pairs meeting the class differs from $(2/k-1/k^2)TU$ by at most $2(T+U)$, using the formula $aU+bT-ab$ for marked counts $a,b$. The exterior pairs meeting the class number at most $(1/k-1/(2k^2))U^2+2U$ by comparing $bU-b^2/2$ to its value at $U/k$. Together with $T^2/4$ mixed endpoint slots and at most $n$ one-sided APs, this gives the leading bound $(5/18)n^2$ for the marked non-APs and rooted step-one APs. All other APs have step at least two and contribute at most $(1/6)n^2+2nH_n$, using $\alpha<5/3$. The resulting bound is at most $(4/9)n^2+4000nH_n^2<\binom n2$.

Otherwise all AP avoiders have step two, since an interval cannot straddle and omit $c$. Their parity is opposite to $c$, and the selected pairs meeting one of them cannot have gcd two. There are no rooted APs of step two and at most $n^2/16+2n$ AP avoiders. For each $d\ne2$ the exact leading expression for the selected non-APs of gcd $d$ and rooted AP members of step $d$ is bounded above by
$$
 \frac{T_d^2/4+(T_dU_d+U_d^2/2)/\alpha}{d^2}\le \frac{n^2}{2\alpha d^2}.
$$
Here $T_d$ is the unscaled sum of the two attained extents and $U_d=n-1-T_d$. The error is at most $(1+24H_n)n/d$, from the one-sided APs, the gcd count between the window and its exterior, and the exterior pair count. Hence $|F|$ is at most $(1/2-1/(8\alpha)+1/16)n^2+4000nH_n^2$, again strictly less than $\binom n2$, since $\alpha<5/3$ and $4000H_n^2/n+1/(2n)<1/80$ at the stated threshold. Thus if there are AP avoiders, the one-sided case gives the required count. If there are none, the $3200n$ non-AP bound suffices.

## From a count of avoiders to their sizes

Let $r_c$ denote the total number of avoiders of $c$, and fix any such avoider $B$. The concentration estimate in the supplied summary is
$$
 \binom{n-1-|B|}{2}\le6r_c+60nH_n^2. \tag{3}
$$
To verify it, use rooted APs of length at least three, and let $T_d$ be the sum of their attained extents at step $d$, in units of $d$. The rooted APs and one chosen private defective pair for each rooted non-AP use mixed endpoint slots without collisions. A private pair inside the window cannot have both points on one side, since a rooted AP attaining that side contains the corresponding triple. There are at most $T_d^2/4$ mixed slots and at most $T_d$ one-sided APs. In the window, the primitive unordered pair count is at least
$$
 \frac{T_d^2}{2\alpha}-2T_dH_{T_d}-T_d/2-1
$$
for $T_d>0$. For this, apply Möbius inversion to the square of $\lfloor l_d/k\rfloor+\lfloor r_d/k\rfloor$. The count of multiples is at most $T_d/k$ and falls short by less than two. Only positive Möbius coefficients can hurt a lower bound, at most $4T_d/k$ each before halving. The tail costs at most $T_d/2$ and the diagonal at most one. Outside the windows count all gcd slots. Since $1/(2\alpha)-1/4>1/20$ and $\sum_d T_d\le nH_n$, this proves
$$
 |F_c|\le\binom n2-\frac1{20}\sum_d T_d^2+2nH_n^2+\frac32 nH_n+n .
$$
It follows that the number of rooted APs of length at least three is at most $5(r_c+2nH_n^2+\tfrac32 nH_n+n)+nH_n$, by using $T_d^2/4+T_d$ per line. Independently the hitting-set estimate bounds rooted non-APs by $\binom{n-1}2-\binom{n-1-|B|}2+E$, using private pairs meeting $B$. Add the two counts and up to $n-1$ rooted pairs. Comparing with $\binom n2+2-r_c$ gives (3) with room in the constant 60.

We obtained $r_c\le325000nH_n^2$, so the right side of (3) is at most $1950060nH_n^2<n^2/25$ for $n\ge2^{112}$. If $q=n-1-|B|\ge\lfloor(3n+2)/10\rfloor$, then $q\ge0.29n$ and $q-1\ge0.28n$ for $n\ge100$, giving $\binom q2>n^2/25$. Hence every avoider satisfies the [sharper near-star hypothesis](../SharperNearStar.md), a contradiction.

**Conclusion.** The written argument proves $t_{\rm ns}(n)=\binom n2+1$ for every $n\ge2^{112}$. This threshold is effective and far too large for direct verification of the residual range. The proof uses elementary marked-gap counting, the previously proved near-star bound, and explicitly estimated mixed counts. The gcd bounds use the reciprocal of $\alpha$ directly and require no evaluation of the Basel sum.
