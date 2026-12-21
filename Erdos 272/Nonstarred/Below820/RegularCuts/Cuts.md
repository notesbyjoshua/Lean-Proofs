# Separating the remaining configurations

Let $F$ satisfy the nonstarred AP-intersection hypotheses, with $|F|>1+\binom n2$ and $n\ge13$. An ordinary interval is regular when every row restricts to the empty set or an AP. We use the proved [width table](RegularIntervals.md) and the [endpoint result](Endpoint.md).

## Consecutive defects

For each three consecutive sites $x<y<z$ in a row with $y-x\ne z-y$, record the cut interval $[x,z-1]$. The triple is private, since any row sharing it would have an intersection containing it with both gaps still consecutive. Regular blocks in an interval partition are equivalent to the cuts hitting all the recorded intervals. In fact a restriction to an interval preserves consecutive sites, and every non-AP contains such a triple.

The minimum cut count $q$ equals the maximum number of disjoint cut intervals. Greedily take a least remaining right endpoint and delete every interval containing it. Each remaining interval starts strictly later than that endpoint. Thus the selected witnesses are disjoint and the greedy cuts are optimal. Their original closed spans may share endpoints and a row can supply more than one witness.

If $q=0$, all rows are APs, already excluded by the endpoint theorem. More directly the number of pairs is at most $n-1-\lfloor(3n+2)/10\rfloor$ under the violation hypothesis by near-star and the star or triangle dichotomy. The [pitch-stock calculation](../Extensions.md#a-configuration-excluded-for-every-nge13) then suffices.

Let $\gamma$ be the largest start $x$ and $\alpha$ the least end $z$ of the defective triples. A prefix ending before $\alpha$ and a suffix beginning after $\gamma$ are regular, and those endpoint conditions are necessary. In particular **every violation has $\gamma\ge2$ and $\alpha\le n-1$**, even at 13. For $q=1$ the possible cuts are exactly $\gamma\le b<\alpha$. If the largest applicable width in the two-regular-parts column is $w$, then $\gamma>w$ and $\alpha\le n-w$. For general $q$ these two inequalities hold using the endpoint column instead.

When $\alpha-\gamma\ge3$, adjoining $[1,\alpha-1]$ and $[\gamma+1,n]$ is legitimate if every row has minimum below $\alpha$ and maximum above $\gamma$. The new intervals then meet each other and every row in APs. The intersection of the enlarged family remains empty. Regularity by itself does not ensure both hitting conditions.

For $q=2$ write $u<v$ for any two cuts giving regular blocks. Let $b_0,b_1$ be the largest applicable widths for the endpoint and arbitrary-position columns. Then necessarily
$$
 u+n-v>b_1,\qquad n-u>b_0,\qquad v>b_0.
$$
The three restrictions come from the middle, first and last blocks respectively. In particular a regular middle block with small *combined* exterior size is excluded even when neither long endpoint interval is regular. The proof pays for rows crossing both cuts by their actual exterior pairs, retaining the original coordinates.

## How several defects cost ordinary rows

Fix $q$ disjoint witnesses. Each cut interval has length at least three. If there are ordinary rows, take any common pivot $v$ of them. No ordinary row can contain a whole witness span. Let $l$ count spans ending at or before $v$, and $r$ count spans starting at or after $v$. At most one straddles $v$ strictly, so $l+r\ge q-1$.

Every ordinary row begins strictly after the largest start in the left group, which is at least $1+3(l-1)$ if that group is nonempty. The symmetric loss on the right is at least $(3r-2)_+$. Thus **the union of all ordinary rows** has length at most
$$
 m=n-(3q-7)_+.
$$
This deduction counts the union of forbidden endpoint ranges, without adding overlapping rectangles. It still applies if the witnesses are in a single row. The $q=2$ case can instead use the endpoint theorem to rule out either of the two length-$(n-1)$ intervals as a member.

Let $h$ bound the largest minimum omitter size, $2\le h\le n/2$. A necessary inequality is
$$
 1+\binom n2 <
 \max(3,h)+S(m,3)+\sum_{d=2}^{\lfloor(n-1)/2\rfloor} S(1+\lfloor(n-1)/d\rfloor,3)
 +V_0(h)+\sum_{i=1}^{h-1} V_i(h-1).
$$
Here $V_i(t)=t(n-i-2)-\binom t2$. Genuine rows use the pitch stock with the new ordinary length and the pair-star bound. For crooked rows order a shortest member by maximal short-row support as in [the first-contact proof](../LowerCutoff.md#small-omitters-sle38), using all rows of size at most $h$. Their intersection is empty by definition of $h$. Every nonfirst site has an omitter meeting an earlier site, so the displayed first-hit bound follows from Jain. The list lengths can be increased to the stated ones since $2h\le n$.

For example [audit.py](audit.py) gives the following exclusions. They are conditional on the stated upper bound on $h$ and lower bound on $q$.

| Order | $h$ at most | $q$ at least |
|---:|---:|---:|
|100|5|13|
|200|7|23|
|300|9|41|
|500|11|56|
|700|13|78|

## Keeping simultaneous omitters in the matching

Return to the notation of the width proof. Write $Q$ for the reserved board pairs and $M=\binom N2-|Q|$. Consider the primary crooked rows and the matched primary AP triples only. Write $P$ for their number. For any sample of omitter traces let $t_2$ count unreserved board pairs meeting **every** sampled trace. All the consecutive edges of a primary row in this count are private within the count, and avoid $Q$. The rows with exactly two board sites must use one of the $t_2$ pairs. Every longer trace uses at least two edges. Hence
$$
 P\le\left\lfloor\frac{M+t_2}{2}\right\rfloor.
$$
More generally if $a_j$ counts those primary traces of length $j$, then $M-P\ge\sum_{j\ge3}(j-2)a_j$. This accounts both for unused pairs and for the number of extra edges spent on longer traces. It does not require any single edge of a longer trace to meet all omitters.

For two sampled traces $B,C$, their common size $w=|B\cap C|$ gives
$$t_2\le\binom N2-\binom{N-w}2+(|B|-w)(|C|-w).$$
A common point hits both, and otherwise one site is needed from each difference. Another useful constraint is that a primary trace of step $d$ meeting a sample of step $e$ must share its residue modulo $\gcd(d,e)$. Thus the pitch restriction of the endpoint proof also applies to multiple-site omitters on the regular board.

The handoff's balanced diagnostic $n=100,b=49,N=51,s=2$ still fails the independent scalar test. The improved secondary allowance is 5,376, the nonunit allowance is 1,683, and the original available $L(49)$ is 576. Even eliminating the multi-site cost cannot suffice in that comparison. The [shared-line estimate](SharedLines.md) below reduces that secondary price to 3,699. The balanced case remains open.

### Multiple steps at once

For a fixed singleton-exterior class, sample omitting rows with AP board traces of steps $e_1,\dots,e_k$ and initial sites $a_1,\dots,a_k$. A primary trace of pitch $d$ has residue $z$ satisfying
$$
 z\equiv a_j\pmod{\gcd(d,e_j)}\quad(1\le j\le k).
$$
If $\gcd(d,e_i,e_j)$ fails to divide $a_i-a_j$ for some two tests, the entire primary pitch disappears. Otherwise there are at most
$$
 d/\operatorname{lcm}_j\gcd(d,e_j)
$$
residues. Indeed differences of any two solutions must be multiples of the displayed lcm. A singleton omitter trace fixes $z$ outright modulo $d$. This applies even when the two omitting rows meet only outside the board, so their board traces need not have mutually consistent residues. On each surviving line the disjoint-edge packing still applies, with the final edge pointing away from the exterior site on either side.

For example two disjoint board parity classes among the tested omitter traces forbid every even primary pitch. There is a second useful consequence when two disjoint traces $A,B$ occur in a single exterior class. Each crooked row of any other singleton class must hit both, so choose $x\in A,y\in B$ in its trace. For each divisor $d$ of $|x-y|$ there is at most one such crooked row of step $d$ with this choice. Two would share the entire step-$d$ segment from $x$ to $y$ and hence a private consecutive edge. The total per other class is at most $\sum_{x\in A,y\in B}\tau(|x-y|)$. This conditional bound needs no assumption about a common pivot across distinct pitches.

## Two exterior sites and a simultaneous bound for separated defects

The [two-site theorem](TwoSites.md) shows that every violation from 13 has a defective triple inside **each** of $[1,n-2]$, $[2,n-1]$ and $[3,n]$. In particular $\gamma\ge3$, $\alpha\le n-2$, and at least one witness lies strictly inside the board. The condition about the interior does not follow just from the two endpoint conditions. Every ordinary member has length at most $n-3$. The ordinary stock at size at least three therefore drops by at least six from $S(n,3)$, since the terms of sizes $n-2,n-1,n$ contribute $3,2,1$. The [new widths](SharedLines.md) can be used throughout the preceding cut tests.

A more precise count works with any number of separated defects. Fix pitch $d$ and a residue line $L$ with $m$ sites. Index that line from 1 to $m$. Record unequal-gap consecutive triples in **row traces on this line**, with spans $[x,z]$ in these indices. For each possible left endpoint $a$ put
$$
 e_L(a)=\min\big(\{m\}\cup\{z-1:[x,z]\text{ recorded},\ x\ge a\}\big).
$$
An interval starting at $a$ on this line is regular exactly up to end $e_L(a)$. Any genuine member of pitch $d$ is such a regular interval, by admissibility including its own AP trace. At fixed pitch the genuine members all use one line and share a pivot on it. Hence the number of size at least three on that line is at most
$$
 P(L)=\max_{1\le v\le m}\sum_{a=1}^{v}
 \big(e_L(a)-\max(v,a+2)+1\big)_+.
$$
This counts the simultaneous endpoint restrictions exactly at the chosen pivot. It is also safe to use only a subset of the recorded defects.

For each active pitch let $r_d$ be its actual residue. Any two active pitches satisfy $r_d\equiv r_e\pmod{\gcd(d,e)}$ because the rows meet. Consequently one integer $w$ realizes **all** these residues. For each prime choose the residue from a pitch with maximal exponent of that prime. Pairwise consistency gives all lower powers, and the chosen prime powers combine by the coprime Chinese remainder theorem. The integer need not be a board point. Thus a valid replacement for the entire genuine stock of size at least three in the cut inequality is
$$
 \max_{w\in\mathbb Z}\sum_{d=1}^{\lfloor(n-1)/2\rfloor}P(L_{d,w\bmod d}).
$$
For a short calculation group pitches into disjoint sets $G$, each with a common divisor $f_G$. Within each group maximize over one residue modulo $f_G$, allowing each pitch its best lift. Summing those independent group maxima only increases the bound. For instance, group all even pitches by parity. This keeps the simultaneous restriction without a search over the full period. The bound concerns genuine rows. Bounding the crooked rows sharply enough in the remaining balanced and separated cases is still open.

## How long traces restrict the crooked rows

The [pivot proof](Pivot.md) complements the simultaneous genuine stock above. If $q$ is the minimum cut count, there is a partition into $q+1$ regular blocks. In a violation at $45\le n\le819$ this forces more than $n^2/40$ crooked rows of size at most $44(q+1)$. It also bounds the second largest minimum omitter size by $33(q+1)$. For $q=1$ the stronger bounds in the single-cut table apply.

One can instead partition into fewer, potentially irregular blocks. Large rows left by the count then have defects in the blocks themselves. The [row-wise deficit bound](Pivot.md#several-cuts-and-separated-defects) quantifies this alternative. It is unnecessary to assume that all rows admit a common longest progression or a common trace residue.
