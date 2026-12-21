# A written cutoff of 758

**Claim.** For every $n\ge758$, the maximum size of a family of distinct nonempty subsets of $[n]$ with empty total intersection and nonempty AP intersections between distinct members is $D=\binom n2+1$.

This is a computer-assisted mathematical argument. The [verified result](../Cutoff820/Main.lean) covers $n\ge820$. The new part covers **758 through 819**. It uses earlier proved inequalities, with new scalar comparisons. It has no multiplicity or intersection-size hypothesis. It does not prove the universal pair-shadow conjecture. The [separate extension estimates](Extensions.md) explain the limitations of trying to exclude repeated progressions one at a time.

The lower construction takes the pairs and triples through one point $c$ and the complement of $c$. Distinct rooted members meet in one or two points, as does the complement with each rooted member. The total intersection is empty and the count is $(n-1)+\binom{n-1}2+1$.

## Setup and dependencies

Suppose $|F|>D$. Put $N=n-1$. Write $s,r$ for the two largest values of $\min_{A\in F,\ x\notin A}|A|$ at distinct points $x$, with $c$ attaining $s$. Write $a$ for the minimum member size. Then $2\le a\le r\le s$. Members shorter than $s$ contain $c$, and those shorter than $r$ contain a fixed pair. By [near-star](../SharperNearStar.md) there are at least four omitters of each site and
$$N-s\ge 0.3N-0.4.$$

A row is a member. Call APs genuine, intervals ordinary, and other sets that are not APs crooked. We follow the [820 argument](../Cutoff820/AllOrders/all820/README.md) with the following changes.

* For small $s$ retain the alternative $a<r$ or $a=r$ in **every** estimate. The worst contact count and the worst allowance for short rows cannot occur together.
* For large $s$ use the actual threshold $s\ge39$ for the intrinsic triple price. Use finite harmonic bounds in both stock estimates.
* Apply the degree estimate for crooked omitters also in the middle range. At the upper end choose the pitch discount according to the pivot position.

All references to individual results below are to the [local all-orders development](../Cutoff820/AllOrders/). We use the underlying inequalities even when the previous assembly theorem assumes $820\le n$. The changes in those applications are given below.

Write
$$
 V_i(t)=t(n-i-2)-\binom t2,\quad
 S(m,b)=\sum_{h=b}^m\min(h,m+1-h),\quad
 H(b)=\sum_{d=1}^{\lfloor N/(b-1)\rfloor}S(1+\lfloor N/d\rfloor,b).
$$
[Jain's lemma](../Cutoff820/AllOrders/Jain.lean) on a board of $n-i$ remaining sites bounds the number of crooked rows through a pair by $n-i-2$. Through a specified site and meeting a list of $t$ other sites, partition by first hit to get $V_i(t)$. In particular rooted crooked rows number at most $V_0(s)$ by a shortest omitter. Genuine rows of one step have one residue and a common pivot on the line because they pairwise intersect. The number of placements of length $h$ through the pivot is at most $\min(h,m+1-h)$ on a line of length $m$. This proves the stock bound $H$.

## Small omitters, $s\le38$

Put
$$
 B(r)=\max_{1\le g<n}\sum_{t\mid g,\ 1\le t\le r-2}
 \left(\binom{r-t}{2}-[t=1]\right),\qquad G=H(r)+B(r).
$$
For a fixed pair of gap $g$ with $t$ steps between its sites, a length-$h$ AP has at most $h-t$ placements. Summing for $3\le h<r$ gives $B$. Thus $G$ bounds genuine rows of size at least three.

If a pair row exists, it contains $c$ for $s>2$. At $s=2$ use its endpoints directly. Count crooked rows through the first endpoint and then those through the second missing the first. There are at most $N$ pair rows by the star or triangle alternative. If instead $r\ge4$ and there are two triples, they share a pair containing $c$. A row missing both sites contains both distinct remaining triple labels, giving at most $n-4$ additional crooked rows. Both estimates are covered by
$$G+N+V_0(38)+V_1(r)+n-4\le D.$$

Otherwise order a minimum row by taking first a point whose support among rows of size at most $r$ is inclusion-maximal among its points. Each point of different support has an omitter of size at most $r$ through the first. If another point has equal support, some such short row misses both, since at most one point belongs to all short rows. Place a point hitting that row second. All equal-support points now have a short omitter meeting an earlier point. For $r\le3$ and no pair row this gives
$$G+V_0(38)+\sum_{i=1}^{r-1} V_i(r-1)\le D.$$
Both displayed numerical tests are in `elementary`.

Now $4\le r\le s$ and there is at most one triple and no pair. Set aside the triple if present, keeping all witnesses from $F$. Let $C,P,G'$ count remaining crooked, ordinary, and nonunit genuine rows. Put $h=[a<r]$. Then
$$
 G'\le g=H(r)-S(n,r)+hB(r),\qquad
 P\le P_* =\min\{S(n,4),S(n,r)+h\binom{r-1}2\}.
$$
The latter extra counts short intervals through a fixed pair. We check $C+P+G'\le J=\binom n2-1$, allowing one more row than needed in the final target.

Let $\delta$ be size minus longest AP length. For $j=1,\ldots,7$ the sum of $\min(j,\delta)$ is at most
$$
 W_j=\sum_{i=0}^{r-h-1}\big(V_i(t_i)+E_j(t_i)\big),\qquad
 t_0=s,\quad t_i=r-1\quad(i>0).
$$
Indeed there are $a\le r-h$ first-hit classes. Each meets its point's omitter list after deletion of the earlier sites. The lists have size at most $t_i$ by the ordering, and padding increases the bounds here. Use $E_1=0$. For $j>1$ sum the largest $t_i$ values of [refinedCorrection](../Cutoff820/AllOrders/FiberCorrection.lean) at span 818 on gaps $1,\dots,N$ with one extra copy for $2g\le N$. Those are all possible repetitions at a fixed site. The theorem `refined_pairs` allows any span bound at least $n-1$.

For $P\ge p$, put $u=\max(0,\lfloor\sqrt{4p}\rfloor-1)$. Use the [intrinsic triple budget](../Cutoff820/AllOrders/FiniteIntervals.lean)
$$
 T=\min\left(\binom n3-\lfloor N^2/4\rfloor,
 \left\lfloor\binom n3+\frac{(u+1)^3+12un+2n-12up}{12}\right\rfloor\right).
$$
An intrinsic triple has its least AP hull missing from its owner, so it belongs to no other member. For $r\ge7$ apply both rows of this table. Outside $e$ exceptional crooked rows, sizes are at least $m$ and there are at least $p'$ ordinary members of size at least $m$.

| $m$ | $e$ | $p'$ |
|---|---|---|
| $r$ | $hn$ | $(p-h\binom{r-1}2)_+$ |
| $s$ | $V_0(s)$ | $(p-S(n,4)+S(n,s))_+$ |

For the first line use Jain through the common pair if $h=1$. For the second use the rooted count. Write $f_i$ for the [certified price](../Cutoff820/AllOrders/FinitePrices.lean) at size $m$ and deficit at least $i$. Use `finite_price` directly, which has no lower bound on $n$. Write $L_i$ for the upper bound on nonexceptional crooked rows of deficit at most $i$. Starting at $C\le W_1$, update by
$$
 jC\le W_j+(j-1)e+\sum_{i<j}L_i,\qquad
 f_j(C-e)\le T+\sum_{i<j}(f_{i+1}-f_i)L_i.
$$
These follow by adding the shortfalls below level $j$ one level at a time. Every exceptional crooked row still pays one clipped unit. Cap each $L_i$ by the current upper bound on $C$.

### How the low-deficit bound is evaluated

This specifies the interface to the prior combinatorial lemmas so the computation can be checked independently of the 820 interval certificates. When $m<2i+2$ use the current count alone. Otherwise take $k=m-i$ and sum over $d(k-1)\le N$, $d\ge1$. Choose a longest AP of pitch $d$ in each such row. Its length is at least $k$. Use the [block width](../Cutoff820/AllOrders/FiniteClique.lean) $t=2+\max_{q\mid d,\ 2\le q\le i+1}\lfloor i/(q-1)\rfloor$, with empty maximum zero. In particular $t\le k$.

* For $l\ge m$ at least $p_l=p'-S(n,m)+S(n,l)$ intervals have length at least $l$. Set $l=\max(m,td,n-(k-t)d)$. If $p_l>0$, their union has at least the least $z$ with $S(z,l)\ge p_l$ sites. Otherwise set $z=0$. By [exterior exclusion](../Cutoff820/AllOrders/FiniteExterior.lean) all off-core sites are outside the union. Thus the clique cap is initially $X=n-z$ by distinct labels and the site count per residue line is $v=$ [lineCap](../Cutoff820/AllOrders/FiniteResidue.lean)$(n,n-z,d)$.
* Reset $l=\max(m,td)$, $w=(t-1)d$, $\rho=(k-t)d+1$. If $2t\le k+1$ and $p_l>0$, also apply [upper_cut](../Cutoff820/AllOrders/FiberCut.lean) with $p_l$. Use the larger of [cutCap](../Cutoff820/AllOrders/FiniteCuts.lean) and the far alternative. The latter is needed only when $4p_l\le(n+1-\rho)^2$. It costs $n$ if $q=p_l-w(n-\rho-w)\le0$, otherwise $n-w-j$ for the largest $j$ with $j(j+1)/2<q$. Decrease $X$ to the smaller of its old value and this bound. Keep $v$ unchanged.
* The contribution is [splitCap](../Cutoff820/AllOrders/FiniteLow.lean)$(n,k,d,i,X,v,\min(d,n-(k-1)d))$. This uses `FiniteSelection.split_lines` with the two caps just obtained, replacing the older numerical cut choice in `pitch_charge`. Its internal bounds are [restrictedCap](../Cutoff820/AllOrders/FiniteAssembly.lean) and [offBudget](../Cutoff820/AllOrders/FiniteCharges.lean). They count all rows through a common block together, regardless of how many times that block is extended.

For each $n,r,s,h$ the checker skips $P$ already covered by $W_1$. At the next uncovered $p$, the updated upper bound $C_*$ covers through $\min(P_*,J-g-C_*)$. A failure to advance is an error. This proves the small-omitter case without assuming monotonicity of the chosen price column.

## Large omitters and few short rows

Now $s\ge39$. Let $p,T$ count pairs and triples, respectively. They all contain $c$. Suppose first $p+T\le N$. Use $X$ for the rooted crooked rows of size at least four, $Y$ for crooked omitters, $P$ for ordinary rows and $G$ for nonunit genuine rows of size at least three, identifying classes with counts. Overcounting short rows is harmless. We need only bound $N+X+Y+P+G$.

If $I$ is the intrinsic count of the crooked omitters, and $q=2s^2/5$, then
$$
 Y\le I/q+n/4,\qquad
 I+uP\le\binom n3+(u+1)^3/12+un+n/6\quad(u\in\mathbb N).
$$
For the first inequality, the only use of $820$ in the [underpayment reduction](../Cutoff820/AllOrders/Charge.lean) is to obtain $s\ge39$, imposed here directly. A row paying less than $q$ has deficit one and pays at least $7s^2/30$ by the same intrinsic price. Its core has at least 38 points. The [near-label injection](../Cutoff820/AllOrders/ExceptionalCount.lean) then gives at most $20\lfloor n/37\rfloor\le3n/5$ such rows, using a common pivot of the row spans, two choices of pivot class, two sides and five residues per pitch. The relative shortfall is at most $5/12$, giving the stated $n/4$. The second inequality is [occupied_estimate](../Cutoff820/AllOrders/Occupation.lean).

Write $x=\min(c-1,n-c)/n$, $\sigma=(s-1)/n$, and
$$
 \Phi(y,\sigma)=(y-\sigma)_+^2/2-(y-2\sigma)_+^2/4.
$$
[arm_step](../Cutoff820/AllOrders/ArmStep.lean) bounds a single genuine pitch $d$ after division by $n^2$ by
$$ x(1-x)/d^2+\Phi((1-2x)/d,\sigma)+1/(nd)+1/n^2.$$
For $G$ sum from 2 through $\lfloor N/2\rfloor$. The error is at most $11/1352$ since $\sum_{2\le d\le409}1/d+1/2<11\cdot758/1352$. The inverse-square sum is less than $129/200$ by the first 100 terms and the integral tail. Since $\Phi(y,\sigma)\le y^2/4$, we always have $G/n^2\le129/800+11/1352$.

If $q\le n$, choose $u=\lceil q\rceil$. Then $u\le q+4/5$ and $I+qP\le n^3/6+q^3/12+qn$. Indeed the excess is bounded by $-n^2/2+1.3n+((n+1.8)^3-n^3)/12<0$. Put $z=s/\sqrt n\in[27/20,8/5]$. Using $X\le sn$ and restoring $N$ rows, it suffices that
$$
 \frac5{12z^2}+\frac{z^4}{75}+\frac{2z}{55}+\frac{129}{800}
 +\frac{11}{1352}+\frac{11}{4\cdot758}<\frac12.
$$
This convex expression passes at both endpoints.

For $q>n$ take $u=n$ to get $I+nP\le n^3/4+n^2$. Thus with $\alpha=n/q$,
$$Y\le\alpha(n^2/4-P+n)+n/4.$$
Write $v=\min(1/4,\sigma-\sigma^2/2)$. We have $X\le vn^2+n$ by $V_0(s)$ and [rooted_quarter](../Cutoff820/AllOrders/JointIntervals.lean). Let $g$ and $j$ satisfy $G/n^2\le g+11/1352$ and $(P+X)/n^2\le j+2/n$. Combining the latter with the $X$ bound with respective weights $1-\alpha,\alpha$, it suffices that
$$
 g+j+\alpha(1/4+v-j)+11/1352+19/(4\cdot758)<1/2.
$$
For $\sigma\le1/16$ use $g=129/800$, $j=1/4+v$ from the ordinary pitch bound, and $v\le1/16$. Otherwise use
$$
\begin{aligned}
g&=(129/200)x(1-x)+\sum_{d=2}^{16}\Phi((1-2x)/d,\sigma),\\
A&=1-x-\sigma-2(1/4-v),\qquad D_1=1/2+2v,\\
K&=1/4+\max_{w\ge0}\{Aw-D_1w^2/2-(w-\sigma)_+^2/2\},\\
j&=\min\{v+x(1-x)+\Phi(1-2x,\sigma),K\}.
\end{aligned}
$$
Higher terms vanish. The first entry for $j$ uses pitch one. For the other reflect to put a common span pivot at $c+Z$, $Z\ge0$. In [joint_intervals](../Cutoff820/AllOrders/JointIntervals.lean) divide by $4n^4$, take $w=\min(Z,(n-c+1-s)_+)/n$, and use $X/n^2\le v+1/n$. The coefficient of $X/n^2$ is $2w-w^2\le1$ and $n-c+2-s\le n(1-x-\sigma)$. This gives the stated $K$ and $2/n$ error.

The maximum uses $w=\max(0,\min(A/D_1,(A+\sigma)/(D_1+1)))\le1$. On a rectangle take the smallest $\sigma$, largest $v$ and $\alpha\le\min(1,5/(2\cdot758\sigma^2))$ since $j\le v+1/4$. The two arm expressions increase with $x$ by $\partial_y\Phi\le y/2$ and the inverse-square sum. Use the smaller $x$ for $K$. Its objective increases with $v$ and decreases with $\sigma$ at fixed $w\in[0,1]$. These are the bounds in `few`.

## Large omitters and many short rows

Suppose $p+T>N$. Let $m=\binom N2-T$ count missing edges of the graph of rooted triples on the exterior sites. A shortest omitter is a vertex cover, so $m\ge\binom{N-s}2$. We use both bounds
$$p+Y\le3N,\qquad p+Y\le N+1+4m/N. \tag{1}$$
If $p\ge2$, all omitters contain the pair labels. Their intersection is an AP since it is an intersection of AP traces on one of at least two omitters. Jain gives $Y\le N-p$. Otherwise $T\ge N$. By [high_edge](../Cutoff820/AllOrders/HighEdge.lean) choose an edge $ab$ of degree sum at least $4T/N$, both degrees at least two. At most $N-2$ crooked omitters contain both. Those missing $a$ contain its neighbours. Two or more such rows share an AP containing the neighbours, so Jain on the other $N-1$ sites gives at most $N-1-\deg(a)$. Allow $N-\deg(a)$ to cover a singleton too. Apply the same argument to $b$. Hence $Y\le 3N-2-4T/N=N+4m/N$, which implies both bounds.

For $s/N\le0.083$ use $H(3)+V_0(\lfloor0.083N\rfloor)+3N\le D$ in `elementary`. For larger $s$ reflect as before. Set $L=c-1$, $B=N-L$, $X=L(B-Z)$, reusing $X$ only in this section. Call the parity case odd if there exists a row consisting entirely of sites at odd distance from $c$. Define
$$
 A(i,j,t)=((i+j-t)_+^2-(i-t)_+^2-(j-t)_+^2)/2.
$$
Let $Q$ count pairs of positive sites relative to $c$ strictly enclosing an ordinary omitter. Such pairs are missing edges. By [enclosure area](../Cutoff820/AllOrders/EnclosureArea.lean), [outside_lower](../Cutoff820/AllOrders/DenseGeometry.lean) and [wing discount](../Cutoff820/AllOrders/Wings.lean),
$$
\begin{aligned}
 Q&\le Q_* = A(Z,B-Z,s),\qquad M=((N-s)^2-N)/2,\\
 m-Q&\ge E=M-\min(Q_*,(N-s-L)_+^2/4),\\
 m-Q&\ge m/2-N/4.
\end{aligned}
$$
For the last inequality, outside the intersection of ordinary omitters, say on $b$ exterior sites, only pairs crossing its two wings can be edges or enclosures. Hence $m-Q\ge\binom b2-b^2/4\ge Q-N/2$. Without ordinary omitters $Q=0$.

Let $R$ count nonunit genuine omitters. For each available [pitch column](../Cutoff820/AllOrders/MiddlePrice.lean) $(\theta,K)$ from `menu` in hundredths, we have
$$
 |F|-D\le R+p+Y-L+(K+3\theta/4)N-\theta(m-Q)-(1-2\theta)V, \tag{2}
$$
where $V=N^2/8-B^2/16-N$ in the odd case and zero otherwise. This is [dense_second](../Cutoff820/AllOrders/DensePrice.lean) before substituting the coarse estimate for pairs and crooked omitters. More explicitly, add `dense_cover`, the ordinary `interval_budget`, `slot_budget` and the [pitch bounds](../Cutoff820/AllOrders/Pitch83.lean) as in `price_menu`. The short rows contribute $p+T$ and $T+Q+(m-Q)=\binom N2$. The interval allowance $1+B$ leaves $-L$ on subtracting $D$. The only use of 820 in this assembly is the replaced `short_off` step. The [even-site estimate](../Cutoff820/AllOrders/EvenStock.lean) needs only $N+2\ge8$ in its final arithmetic. Equivalently there are at least $(N-2)/2$ even sites, every pair of them is missing in the odd case, and at most $(B+2)^2/16$ are positive enclosures by the two wings. These estimates give the displayed $V$.

If $s/N>0.502$, then $R=0$ since $s>N/2+1$. Put $e=1/N$ and $m_0=(0.3-0.4e)(0.3-1.4e)/2\le m/N^2$. Use the second bound of (1). For $Z<0.02N$, $Q\le ZN$ and the first column gives
$$ (|F|-D)/N^2\le 2.305e+e^2+0.0028-(0.14-4e)m_0.$$
Otherwise use the second column and $m-Q\ge m/2-N/4$ to get
$$ (|F|-D)/N^2\le 2.17e+e^2-(0.085-4e)m_0.$$
Both increase with $e$ here and are negative at $1/757$.

### The middle range

Take $0.083\le s/N\le0.502$. Define for steps through $\lfloor N/(s-1)\rfloor$
$$
 A_d=A(Z/d,(B-Z)/d+1,s-1/2)+1/8,\quad
 S_d=A(N/(2d)+1,N/(2d)+1,s-1/2)+1/8.
$$
Set $S_2=0$ outside the odd case. By [spaced_sum](../Cutoff820/AllOrders/MiddleStock.lean), $R\le\sum_{d\ge2}\max(A_d,S_d)$. By [joint_step](../Cutoff820/AllOrders/FirstEstimate.lean), the genuine count of size at least four is at most
$$
 X+N+1+A_1+(129/200)X+6N+
 \sum_{d\ge2}\max(A_d,S_d-X/d^2).
$$
Indeed the rooted rectangle allowance per pitch is $X/d^2+N/d+1$. Size at least four limits $d$ to $N/3$, and $\sum_{d=2}^{272}1/d+1/3<6$. A noncentral residue replaces the whole rooted rectangle. Add $3N+sN-s^2/2$ by (1) and first contact, and subtract $N(N+1)/2$ to get the comparison `first`.

Use two further comparisons from (2). The first uses $3N$ and $E$. For the other retain the $4m/N$ from (1). Since $4/N-\theta<0$ and $m\ge M$, replace
$$p+Y-\theta(m-Q)\quad\text{by the upper bound}\quad
 N+1+2(N-s)^2/N-\theta(M-Q_*).$$
This relaxation discards a further saving of two. It permits uniform scaling.

For clarity, divide all comparisons by $N^2$ fixing the ratios $s/N,L/N,Z/N$. In the stock areas a unit becomes $e=1/N$, the final rounding term becomes $e^2/8$, and the pitch limit becomes $\lfloor1/(s/N-e)\rfloor$. Each stock upper bound increases with $e$. The subtracted $E/N^2,M/N^2,V/N^2$ decrease. Combine the negative linear term from the target in `first` with its positive linear allowances. All remaining errors increase with $e$, so evaluate at $N=757$ in real board units.

In `many`, use lower endpoints for $L,s$ in the stock areas. For fixed arm sum the area is maximal at the feasible point closest to balance. Maximize $X$ at the lowest $Z$ by projecting $(N-Z)/2$ onto the $L$ range. The combined stock is nondecreasing in $X$ by the inverse-square bound. Use upper $s$ for the contact term, lower $L$ for $V$, and only discounts available at the lowest $Z$. For $E$ use upper $s$ except in $Q_*$, maximized separately, since $y^2/2-\min(Q_*,(y-L)_+^2/4)$ increases in $y=N-s$ at fixed $Q_*$. The same choice works for the degree comparison because the net coefficient of $(N-s)^2$ is negative. Thus each accepted box proves a strict upper bound throughout it. This exhausts the cases.

## Replay

Run `CXX=g++-15 python3 -B check_758.py` in this directory, or set `CXX` to a C++17 compiler supporting undefined-behavior traps. The [rational checker](check_758.py) reads the seven previously verified price columns from the repository, compiles the [small-omitter checker](short_758.cpp) in a temporary directory and bisects closed rational boxes. It skips only boxes strictly outside $L+Z\le N$. The square root in the integer calculation is corrected by integer comparisons. No candidate families are generated.

The run passed the elementary and endpoint tests, 177,653 ordinary-count intervals, 368 few-short-row boxes and 6,401 and 425 middle-range boxes without and with the odd row respectively. The new proof and the transcription of the bounds into these checks remain outside Lean.
