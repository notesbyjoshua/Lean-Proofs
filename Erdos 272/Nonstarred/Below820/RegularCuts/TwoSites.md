# Two exterior sites, including opposite ends

**Theorem (written proof with finite checks).** Let $n\ge13$. Let $F$ consist of distinct nonempty subsets of $[n]$, with empty common intersection, and suppose every two distinct members meet in a nonempty arithmetic progression (AP). If for some interval $I$ of length $n-2$ every member has empty or AP trace on $I$, then
$$ |F|\le D(n)=1+\binom n2. $$

This includes $I=[2,n-1]$. It suffices that one member contain the whole interval. The new ranges relative to the [previous estimates](RegularIntervals.md) are $13\le n<78$ at an end and $13\le n<104$ in the middle. The proof below treats all placements together up to 103 and uses the previous table above that. No claim about an arbitrary family at order 13 follows from this hypothesis alone.

## The four lists

Translate the regular interval to $[1,N]$, where $N=n-2$. A singleton member would force a common point. Classify rows by their exact exterior part, writing $H,X,Y,C$ for $\varnothing,\{i\},\{j\},\{i,j\}$ respectively. Only $C$ can have an empty board trace. Throughout, size and pitch of a trace refer to the board.

If either singleton-exterior class occurs, name the sites so that $X$ contains a shortest trace across those two classes. Otherwise use either naming. After reflection the ordered pairs $(i,j)$ to check are $(N+2,N+1),(0,N+1),(N+1,N+2)$.

Some row omits $i$. Take the first such row $B$ in order of increasing trace size, breaking ties by $H$ before $Y$ and then by increasing board bit mask. Write $s$ for its trace size. Both $H$ and $Y$ have minimum trace size at least $s$. Every $X$ trace meets the trace of $B$. Every $Y$ trace also has a fixed test of size at most $s$ that it must meet. If $B$ belongs to $H$, use $B$. If $B$ belongs to $Y$, use the guaranteed $X$ trace of size at most $s$. This distinction matters because two $Y$ rows may meet only at $j$.

If $s>\lceil N/2\rceil$, all the omitter traces are intervals and every two overlap in at least two consecutive sites. Each full intersection between distinct omitters is therefore an ordinary interval by admissibility. Apply [O’Keefe v1, Proposition 23.1, p. 173](https://zenodo.org/records/25211062/files/Erdos272-v1.pdf#page=173). The proposition needs a nonempty set of omitters and ordinary pairwise intersections among them. It imposes no interval condition on the other rows. This is an external input. The remaining proof takes $1\le s\le\lceil N/2\rceil$.

## The two-site charge

**Lemma.** At most $N$ members of $C$ have a nonempty board trace.

With both exterior sites on the right, charge the least board point. Two rows sharing that point must have a common ordinary interval from it to $N+2$ because their intersection contains the two adjacent exterior sites. If it is the minimum for both they are equal.

For opposite ends put $g=N+1$. If two $C$ rows share $x$ on the board, their intersection is an AP from 0 to $g$ whose step divides $\gcd(x,g)$. Hence both traces contain the entire set
$$ G_x=\{\gcd(x,g),2\gcd(x,g),\ldots,g-\gcd(x,g)\}. $$
If $G_x$ is missing even one site from a trace containing $x$, charge that trace to $x$. Such a charge is private among **all** $C$ rows.

Consider now a nonempty trace $T$ with $G_x\subseteq T$ for every $x\in T$. Let $m=\min T$. Then $m\mid g$, the trace contains $G_m$, and its maximum is $g-m$. Indeed every $x\in T$ has $\gcd(x,g)\ge m$ and $x\le g-\gcd(x,g)$. If $g=2m$ the trace is a singleton. Otherwise the AP step $h$ of $T$ divides $m$ since $m,2m\in T$. Write $a=m/h$ and $Q=g/h$. The scaled trace is the full interval $[a,Q-a]$, with $Q\ge3a$. Every integer $z$ in that interval satisfies $\gcd(z,Q)\ge a$.

For odd $Q$ take $z=(Q-1)/2$, coprime to $Q$. For even $Q$ and $a\ge2$, take $z=Q/2-1$, whose gcd is at most two. Thus a finer trace requires $a=2$ and even $Q$. When $4\mid Q$, the same $z$ is odd and its gcd is one. When $Q\equiv2\pmod4$ and $Q\ge10$, take $z=Q/2-2$, an odd integer in the interval whose gcd divides four. This leaves exactly $Q=6$, $a=2$.

The complete grids $T=G_m$ charge their distinct minima. The only exceptional trace is $\{2h,3h,4h\}$ with $g=6h$. Charge it to $4h$, which does not divide $g$ and so is never a grid minimum. Every charge belongs to the trace making it, so none collides with the private charges. This proves the lemma.

**Failed shortcut.** A trace containing $G_x$ at all its sites need not be a complete grid. At $g=6$ the row $\{0,2,3,4,6\}$ can coexist with both the step-two and step-three grids, sharing every interior point. Omitting this case would invalidate the proof.

The same lemma holds for any fixed exact two-site exterior pattern of a longer complement. For opposite sites, the proof still applies with the actual distance $g$, since all sites strictly between them in the row belong to the board. For two sites on one side, their gap fixes the step of any intersection sharing a board point, as there is no intervening exterior point of either row. The farthest board point again determines the row if shared as the farthest point. In fact for any fixed exterior pattern with at least two sites on one side, use the two nearest on that side. This gives the same $N$ bound per pattern, though summing over patterns can be too expensive.

## A common line for several classes

This part works for an arbitrary number of exterior sites. For any pitch $d$ consider traces of **exact** pitch $d$ with at least two sites. On each residue line $L$ use consecutive board edges. Assign a singleton-exterior trace all its edges, except that if the row is a genuine AP, assign just its edge farthest from the exterior site. Within one class these assignments are disjoint. If two traces share an edge their full intersection contains that edge with no intermediate point and also their exterior site. It must be a step-$d$ AP, forcing both rows to be genuine extensions to that site. Distinct such extensions have different farthest edges.

For each class $k$ and line $L$, let $p_{kL}$ be the maximum packing of disjoint assigned edge intervals in the candidate list. Compute it by taking the earliest finishing compatible interval each time. Replacing the first choice in any optimum by that finisher leaves the rest available. Let $h_L$ be the maximum depth of candidate $H$ traces on the line. Actual $H$ traces of pitch $d$ are pairwise intersecting intervals on one line and share a site.

If two singleton-exterior classes are active, every trace in one must intersect every trace in the other on the board. This forces **all** active classes to one line. An active $H$ forces the same restriction. Thus the joint price for $H$ and the singleton-exterior classes at this pitch is at most
$$
 \max\left(\max_k\sum_L p_{kL},\quad\max_L\Big(h_L+\sum_k p_{kL}\Big)\right).
$$
More generally, two rows on different lines of this pitch must have intersecting exterior parts. If one singleton class occurs on two different lines, **every** row of that board pitch contains its exterior site, even among larger exterior patterns. This extends the [blocked-step argument](Endpoint.md#two-catalogues-on-the-same-line).

With just two exterior sites, cap each separate sum in the first term by
$$
 s(1+\mathbf1_{2d<N})+\left\lfloor\frac{N-1}{d}\right\rfloor-1.
$$
Indeed all traces in that class meet its fixed test of at most $s$ sites. Except for genuine extensions with at least three board sites, each pays an assigned edge incident to a test site. At pitch $d$ each test site has at most two incident edges, and at most one if $2d\ge N$. There is at most one genuine extension per length, with maximum length $1+\lfloor(N-1)/d\rfloor$ on the board. For traces of size one in $X,Y$, allow the larger of the two list sizes or two if both occur, capped by $\max(s,2)$. When both occur their sites must agree.

## Larger orders and longer tests

Use the following scalar comparison for $78\le N\le101$, also for $52\le N\le77$ with $s>6$ and $66\le N\le77$ with $s>3$. In the notation of [the regular interval proof](RegularIntervals.md#matching-and-stock), it suffices that
$$
 R_{\rm total}(N,2,s)+\sum_{d=2}^{\lfloor(n-1)/2\rfloor} C_d(s)+N+1\le L(N-s),
$$
where $R_{\rm total}$ is the secondary allowance including the possible remaining pairs, implemented as `secondary(N,2,s)`. To see this, the primary matching, boundary intervals and primary pairs leave $L(N-s)+N+1$. The entire $C$ list costs at most $N+1$ by the lemma, including the empty trace. The genuine nonunit stock and secondary bound cover the same remaining rows as before. For ordinary rows with exactly one exterior site and at least two board sites, one side costs at most $N-1$. If both sides occur, the shortest prefix and suffix lengths $a,b$ on the board satisfy $a+b\ge N+1$. Their combined cost is at most $2N+2-a-b\le N+1$. This explains the last term. For $N\ge102$ use the previous arbitrary-position estimate and the existing cutoff at 820.

## Finite verification

[The checker](two_sites.cpp) constructs the AP lists for each permitted $B$ and retains later omitters and all other candidates compatible with it, including $B$ itself. Compatibility tests full intersections, allowing the tested row itself. With disjoint exterior parts only board overlap is needed since the nonempty intersection of two APs is an AP. For $N\ge40$ the program uses the flat charge $N+1$ for $C$ and leaves that class out of the lists. For smaller $N$ it retains $C$ and counts its empty trace separately. Nonempty traces cost at most the number of available minima on one side, or the smaller of $N$ and the number of candidates at opposite ends.

Sum the pitch bounds, the singleton bound and the $C$ charge. If this exceeds $D(n)$, test each candidate by conditioning the lists on its presence. Delete it when the resulting bound is at most $D(n)$ or when the required short $X$ witness for $B\in Y$ disappears. Repeat until the bound closes, $B$ is eliminated, or no candidate is removed. Repricing during a pass retains all untested rows. These operations preserve every hypothetical violating family with the specified $B$, by induction.

Only with all four lists present, use [few_avoider_bound](../../NearStarLean/GlobalCatalogue.lean#L328). In a violation every site has at least four omitters. Check sites of $B$ directly. If deletion stalls, choose a board site with the fewest available omitters. Restrict the lists in turn to candidates compatible with one such omitter. If at most three of these tests remain unresolved, the original case closes. This rule is used to depth at most two. The implementation returns failure on an unresolved initial witness. It never enumerates subsets of candidate families.

Run in this directory with Python 3.10+ and a C++17 compiler supporting 128-bit unsigned integers.

```sh
python3 -B two_sites.py
g++-15 -O3 -std=c++17 two_sites.cpp -o /tmp/erdos272-two-sites
/tmp/erdos272-two-sites
```

[The independent domain count](two_sites.py) checks 1,805 scalar comparisons and predicts 1,008,678 initial witnesses, including all three placements. For each size $s\ge2$ there are $2\sum_{d\ge1}(N-(s-1)d)_+$ possible omitters per placement, and $N$ at size one. The program also checks the grid classification through span 500 as a diagnostic. The classification proof has no span cutoff.

The C++ replay passed all **1,008,678** witnesses. Of these 864,050 closed at the initial price. There were 51,278,415 price evaluations, 178 first-level and 35 second-level uses of the extra omitter test. The replay used disjoint inclusive ranges of $N$ as optional command-line arguments. Boundaries were 11–22, 23–27, 28–31, 32–35, 36, 37–39, 40–44, 45–48, 49–51, 52–56, 57–60, 61–65, 66–71 and 72–77. The code uses bits 0 through at most 79. The stored depth is bounded by the number of intervals on 77 sites, below $2^{16}$. This is a computational part of a written proof, outside Lean.
