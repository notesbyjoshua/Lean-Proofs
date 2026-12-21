# What repeated progressions force

Throughout, $F$ is a nonstarred family on $[n]$ whose distinct members meet in nonempty arithmetic progressions. A set is covered if some member contains it. Write $u(P)$ for the number of members containing $P$. None of the transfer lemmas requires near-extremal size. The exclusion in the last section uses it essentially.

## Transferring multiplicity with avoiders

Let $P$ be a covered $k$-term progression with $k\ge2$ and step $d$. For each site $b$ outside $P$, let $H_b$ be the least progression containing $P\cup\{b\}$. Its step is $\gcd(d,|b-\min P|)$ and its endpoints are the extreme sites of the union. Every AP containing that union contains $H_b$.

**Direct transfer.** Let $B\in F$ miss $P$. Form the inclusion-minimal distinct hulls $\mathcal H$ among $H_b$ for $b\in B$. Then
$$
 u(P)\le |B|+\sum_{H\in\mathcal H}(u(H)-1)_+.
$$
In fact a site $b$ used by two rows through $P$ forces its whole hull into every row through $P$ using $b$, by taking intersections. Sites used only once account for at most one row each. More precisely, group the sites of $B$ under minimal hulls they contain, assigning each minimal hull its own generating site. In a group of size $t$, either every site is used at most once, or one site forces the minimal hull and all rows using any repeated site contain that hull. Thus at most $t-1+u(H)$ rows are needed in the latter case. Sum the bounds.

For a unit interval $P$ and $B$ strictly to its right, **at least $u(P)-|B|+1$ members contain the entire interval through the nearest point of $B$** whenever $u(P)>|B|$. The loss is paid once, irrespective of distance. For example, 40 occurrences and a disjoint triple on the right force 38 occurrences through its nearest point. The same conclusion holds at any step if the avoider lies beyond the end on the same residue line. If a unit interval has avoiders on both sides, intersect the two conclusions. When both transfers apply at least $u(P)-|B_-|-|B_+|+2$ rows contain the interval joining the two nearest sites.

**Size bound without a disjoint avoider.** Use the immediate extensions $\mathcal E(P)$ from [the merger argument](Separation.md), including prime refinements. Connect two rows through $P$ when they share an extra site. If $h$ is the number of components,
$$
 u(P)\le h+\sum_{Q\in\mathcal E(P)}(u(Q)-1)_+.
$$
Indeed the extensions give cliques covering every edge, and each clique needs at most its size minus one mergers. Remainders of representatives from distinct components are disjoint. Thus $h\le|B|$ for any disjoint avoider $B$. More generally, writing $a$ for minimum row size and $s_x$ for minimum size missing $x$, we have
$$
 h(a-k)_+\le n-k,\qquad (h-1)(s_x-k)_+\le n-k-1\quad(x\notin P).
$$
At most one component uses $x$. In particular at $700\le n\le757$ a nine-term AP occurring 40 times and missing a site of omission threshold at least 39 has at most $1+\lfloor747/30\rfloor=25$ components. It cannot be maximal among shared APs. At least 15 mergers are needed. Its step is at most 94, with at most three different prime factors, so one of at most five extensions occurs at least four times. This conclusion requires that the high-threshold site be outside the AP.

**Why transfer cannot preserve multiplicity in general.** On $[21]$ take every interval $[i,j]$ with $1\le i\le6$ and $15\le j\le21$, together with $\{15,16\}$ and $\{6,16\}$. The family is admissible and nonstarred. The interval $[6,14]$ occurs 42 times. Its two maximal shared extensions are $[1,20]$ and $[2,21]$, each occurring twice. The family has only 44 members. This disproves a general transfer to a high-multiplicity maximal extension based on repetition alone.

## Outside sites and overlapping intervals

For a covered ordinary interval $P$ of length $k\ge2$, take the maximal consecutive run $R_A$ containing it in each row $A\supseteq P$. Their union $U$ is an interval. Every site of $A\setminus R_A$ belongs to no other row through $P$, since sharing it forces the interval joining it to $P$. It is therefore outside $U$. With $w=|U|$,
$$
 \sum_{A\supseteq P}|A\setminus R_A|\le n-w,\qquad
 u(P)\le n-w+\lfloor(w-k+2)^2/4\rfloor.
$$
The second bound counts end choices for all genuine rows through $P$. If $w=n$ every such row is an interval. Large multiplicity and many crooked occurrences therefore compete for the same sites.

A related bound works for a pair $x<y$ of gap $g$. Let $U$ be the union of all covered intervals containing both, assumed nonempty. For any row through the pair its trace on each such interval is an AP, by intersecting with an owner and restricting to the interval, or taking the whole interval for the owner itself. These APs all agree between $x$ and $y$, hence have the same step $d_A\mid g$ for that row. They glue to an AP on $U$. Let $R_A$ be its maximal extension in $A$ at that step.

If two steps are comparable by divisibility, say $d_A\mid d_B$, any common extra site is in $R_B$. Indeed the intersection has step $d_B$ between $x$ and $y$, hence throughout. Thus for any site outside $U$ the steps of rows using it **outside their runs** form an antichain of divisors of $g$, without duplicates. For $b(g)$ the maximum size of such an antichain, and $\delta$ the deficit from a longest AP,
$$
 \sum_{A\supseteq\{x,y\}}\delta(A)
 \le\sum_A |A\setminus R_A|\le b(g)(n-|U|),
$$
where both sums range over rows through the pair. In particular the coefficient is one for prime powers and for $g=1$. On a retained board one may replace $n-|U|$ by the number of retained sites outside $U$.

The coefficient one fails at gap six. On sites $0,\ldots,12$ take
$$\{0,2,4,6,12\},\quad \{0,3,6,12\},\quad [0,11],\quad \{2,3\}.$$
For $0,6$ the first two rows each have deficit one and use the same exterior site 12. Their intersection is $\{0,6,12\}$. All other intersections are APs, and the total intersection is empty.

## A configuration excluded for every $n\ge13$

**Theorem.** If two covered intervals together span $[n]$ and their overlap has at least $n-3$ sites, then $|F|\le\binom n2+1$ for every $n\ge13$. The intervals themselves need not be members.

Assume a violation. The [near-star theorem](../SharperNearStar.md) bounds every omission threshold by $s_*=n-1-\lfloor(3n+2)/10\rfloor$. Pair rows form a triangle or star, so they number at most $s_*$ by taking a shortest omitter of the hub. Let $H(3)$ be the pitch stock from [the cutoff argument](LowerCutoff.md). The slack
$$
 \binom n2+1-s_*-H(3)
$$
is one at 13 and at least two for every $n\ge14$. The [integer check](check_extensions.py) verifies through 99. For $n\ge100$, sum $(n/d+2)^2/4$ through $N/2$ with $N=n-1$, obtaining $H(3)\le329n^2/800+n(1+\log(n/2)+1/2)$ by the harmonic integral bound and $\sum_{d\ge2}d^{-2}<129/200$. Use $\log(n/2)\le4+(n-100)/100$ and $s_*\le n$. Substitution gives slack greater than two. Thus the full board cannot itself be covered since all members would be APs.

Reflect and shrink the two intervals if needed to obtain coverage of $[1,n-1]$ and $[3,n]$. Write $J=[3,n-1]$. Every crooked member must use $n$ and one of $1,2$, since any row contained in a covered interval is an AP. It uses at most one site of $J$, since two would glue its AP traces into a single progression as above.

Let $t$ be the number of different interior sites of crooked members. A crooked member containing $1,2,n$ and an interior site can only use site 3 by its trace on $[1,n-1]$. For a fixed interior site $x$, all crooked members using it lie in $\{1,2,x,n\}$ and contain $x,n$, giving at most two by [Jain on the retained board](../Cutoff820/AllOrders/Jain.lean). Thus when every crooked row has an interior site, there are at most $2t$ crooked members.

If no ordinary row of size at least three lies in $J$, the number of ordinary rows of size at least three is at most $2n-4$. Indeed they start at 1 or 2 or end at $n$, and all contain a common pivot $v$. The first two classes contribute at most $n+1-\max(3,v)$ and $n+1-\max(4,v)$, and the remaining class at most $(v-2)_+$. The total number of crooked members is at most $2(n-3)+2$ by the preceding trace description, allowing also $\{1,2,n\}$. The ordinary saving $S(n,3)-(2n-4)\ge2n-4$ for $n\ge13$ absorbs them, since $S(n,3)=\lfloor(n+1)^2/4\rfloor-3$.

Otherwise every crooked row has an interior site, and every ordinary member inside $J$ must contain **all** $t$ sites, by meeting every crooked row. Take $t\ge2$ first. For length $h\ge3$ the number of ordinary rows is at most
$$
 M_h=\min\{h,v,n+1-v,n+1-h,(h+1-t)_+ + [h\ge v]+[h\ge v-1]+[h\ge n-v+1]\}.
$$
The last entry counts interior placements containing the $t$ sites and the three possible boundary placements through $v$. The [same checker](check_extensions.py) verifies $S(n,3)-\sum_h M_h\ge2t-1$ for $13\le n\le24$, $1\le v\le n$, $2\le t\le n-3$.

For $n\ge25$ put $m=\lfloor(n+1)/2\rfloor\ge13$. When $t\ge5$, lengths 4 through $m$ alone save at least $\sum_{h=4}^m\min(h-3,t-4)$. This concave function of $t$ dominates $2t-1$ at both endpoints $5$ and $2m-3$, since $m-3\ge9$ and $(m-3)(m-2)/2\ge4m-7$. When $2\le t\le4$, a pivot within the first or last seven sites loses at least $\sum_{h=8}^{13}(h-7)=21$ placements. Otherwise lengths 3 through 6 have no boundary placements and save $4(t-1)\ge2t-1$. In all cases the stock saving plus the initial slack covers the crooked rows.

Finally $t=1$ costs at most two rows. This leaves only $n=13$ with no ordinary stock saving. Then the common interval pivot must be 7 by the length-seven count, and all three length-three intervals through 7 must occur. They lie in $J$ and share only site 7. But $\{1,7,13\}$ is genuine and $\{1,2,7,13\}$ has a forbidden trace, leaving at most $\{2,7,13\}$. This gives the contradiction.

**Consequence for multiplicity.** For any unit $k$-term interval with $n-k\ge4$, a violation requires
$$u(P)\le \lfloor(n-k+2)^2/4\rfloor-2.$$
For $w<n$ use the earlier run bound, nondecreasing in $w$, at $w=n-1$. At $w=n$ every occurrence is an interval, the full board is forbidden, and at most one of the two length-$(n-1)$ intervals is available. If $P$ touches the boundary there are only $n-k+1$ choices even before exclusions. In particular no nine-term AP can occur eight times in a violation at 13, since every such AP there has step one. This does not force eight occurrences.

### Wider ends

The same reasoning gives a general necessary condition. Put $D_0=\binom n2+1-s_*-H(3)$. If $[1,n-b]$ and $[a+1,n]$ are covered and overlap in at least two sites, every crooked member uses both exterior pieces of sizes $a,b$. Partition by the first hit in each. Jain on the remaining board bounds their total by
$$
 \sum_{i=0}^{a-1}\sum_{j=0}^{b-1}(n-2-i-j)=ab(n-1-(a+b)/2).
$$
Consequently a violation requires $ab(n-1-(a+b)/2)>D_0$. In particular, for a unit $k$-term window whose runs reach both ends, choose a left-reaching and a right-reaching run. Their overlap contains the window. We must have $\lfloor(n-k)^2/4\rfloor(n-2)>D_0$. When this fails the outside-site bound can use $w\le n-1$. These are constraints on the extensions of a window. They still allow many repetitions when the window is short relative to the board.
