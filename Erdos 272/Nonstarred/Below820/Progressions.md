# What a counterexample must contain

This is a written argument. It does not use a board-size cutoff, a search over families, or a new Lean result.

Let $F$ be a finite family of distinct nonempty finite sets of integers. Assume that different members meet in a nonempty arithmetic progression (AP) and that no point is common to all members. Let $P$ be the pairs contained in members. Call an AP **covered** if it is contained in at least one member. It need not be a member or even be shared.

**Theorem 1.** If $|F|>|P|+1$, then either a member contains two different eight-term APs each shared with another member, or some covered seven-term AP realizes at least three of its four maximal proper AP subsets as exact traces of members. In particular, if there is no covered seven-term AP, then
$$
 |F|\le |P|+1.
$$
Since $|P|\le\binom n2$ on $[n]$, this applies to any violation of the target cardinal bound. This removes the board-size restriction from the last reduction in [the induced-path analysis](../InducedPaths/Proof.md#a-covered-core-reduction-for-orders-thirteen-and-fourteen).

**Theorem 2.** Suppose there are no two-point members. If the pair-shadow bound fails, at least one of the following configurations occurs.

1. Some covered seven-term AP $W$ has all four of the following as exact traces $A\cap W$ of members. In coordinates $W=\{0,1,\ldots,6\}$ they are
   $$
   \{0,3,6\},\quad \{0,2,4,6\},\quad [0,5],\quad [1,6].
   $$
2. There are seven-term **members** of steps $d$ and $3d$. Their starts are congruent modulo $6d$. Thus the longer span contains both endpoints of the shorter one or the windows touch at an endpoint.
3. At each of two different steps $d$, there are two seven-term **members** whose starts differ by $2d,4d$ or $6d$. The two pairs can be chosen with a common integer strictly between their respective centres.
4. A seven-term **member** and a five-term **member** have the same endpoints.
5. Some distinct members share a nine-term AP, or there are three distinct members $A,B,C$ with $|A\cap B|=|A\cap C|=8$ and $|B\cap C|\le7$. In the latter case the two eight-term intersections in $A$ are different.
6. A covered eight-term AP has both of its consecutive seven-term windows realizing both sparse traces $\{0,3,6\}$ and $\{0,2,4,6\}$ in their own coordinates. Their common six-term trim is the trace of no member on either window. At least one window realizes its other six-term trim.

In cases 2–4 the seven-term members singled out by the proof each realize exactly three of the four displayed traces, unless case 1 already holds. The two extra possibilities when pair members are allowed are described below.

If there are no pair members, no eight-term AP is covered and all covered seven-term APs have the same step, only cases 1 and 4 need consideration. For odd step only case 1 remains. This applies to any number of such windows. Case 2 needs span at least 18. Case 3 needs a step at least two and total span at least 16. Both are therefore impossible on boards of size at most 16.

## The diagonal estimate

Write $a_j(S)$ for the number of $j$-term APs contained in $S$. For any nonempty finite set $S$ of integers, put
$$
 G(S)=\binom{|S|-1}{2}-a_3(S)-a_4(S)-a_6(S)+a_7(S).
$$
Then $G(S)\ge0$, with equality exactly for APs of length at most seven. Moreover $G(S)\ge2$ when $|S|\ge9$.

A run is a maximal consecutive progression at a fixed positive step in $S$ with at least three terms. We distinguish steps. Each three-term AP lies in exactly one run at its own step. A run of length $l$ contributes $l-2$ triples and $l-3$ four-term windows at that step. Its contribution to $a_6-a_7$ is one if $l\ge6$ and zero otherwise. Consequently, if $b$ counts runs of lengths three through five,
$$
 G(S)=\binom{|S|-1}{2}-2a_3(S)+b.
$$
Call a point a centre of a run if it is an interior term, the centre of one of its triples. For $s=|S|$, list the points in increasing order. Let $f_i$ count runs with the $i$th point as a centre and $m_i=\min(i-1,s-i)$. Reflection across that point gives $f_i\le m_i$. Put $M=\max m_i$ and $D=\sum_i(m_i-f_i)$. Summing the two halves of the sequence gives
$$
 G(S)=2D+b-M.
$$

### Following runs at doubled steps

Fix a median point $x$ of rank $j$ with $m_j=M$. We inject the runs with centre $x$ into the short runs counted by $b$. A short run maps to itself. For a long run $a,a+d,\ldots,a+(l-1)d$ use either of the following runs at step $2d$.

* The right continuation starts with $a+d,a+3d,a+5d$. Its first point is exactly $a+d$ since $a-d$ is missing. Its first centre is $a+3d$.
* The left continuation is the reflection, with last centre $a+(l-4)d$ and last point $a+(l-2)d$.

When $x<a+3d$, go right. When $x>a+(l-4)d$, one may go left. Pick an available direction. All centres of the new run are strictly on the chosen side of $x$. Continue in that direction while the run is long.

If neither direction is available then $l\ge7$ and
$$
 3\le (x-a)/d\le l-4.
$$
Choose the even- or odd-indexed subsequence of the parent that omits $x$ on its whole lattice. If both omit it, take even indices. The subsequence already has centres strictly on both sides of $x$. Indeed its first centre has index 2 or 3 and its last has index $l-4$ or $l-3$, and equality with $x$ is excluded. Extend this subsequence to a maximal run at step $2d$. Continue the rule on the new run. This choice also works when the median lies between two lattice points.

Steps double, so each chain ends at a short run. Chains are disjoint. A run with centres strictly to the right can only be reached by going right, and its first term and step determine its parent start and step. The length is then determined by maximality. The left case uses the last term. A reached run with centres on both sides and omitting $x$ must come from the subsequence rule. Its nearest terms below and above $x$ already belonged to the parent, since the original subsequence straddled $x$. Either term and half the new step determine the maximal parent uniquely. No starting run can be reached from another. This proves $b\ge f_j$, whence $G(S)\ge D\ge0$.

### Equality

Equality forces $D=0$ and $b=f_j$. Every short run must be used, for **any** allowed choices. In fact every run occurs on the chains. An unused long run cannot have $x$ as centre. If all its centres are on one side, follow that side. Otherwise choose an available direction as above. The resulting path cannot enter a used chain by uniqueness of the parent, and would give an unused short run. Also, no used run can have two available outward choices leading strictly to opposite sides. The unused choice would start a disjoint path by the same uniqueness argument.

Let $y$ be the immediate successor of $x$ and $h=y-x$. Every step of a run with centre $y$ is a power of two times $h$, and these powers have no gaps. To see this, a run with both centres $x,y$ has step $h$. If a run with centre $y$ was reached by going right, its first centre must be $y$ since all centres are above $x$. This first centre is also a centre of the parent. If reached by the subsequence rule, $y$ is the nearest term above $x$ and was an interior term of the parent because the original subsequence already had a centre above $x$. Going left could not produce $y$. Thus following parents back to the start preserves $y$ as centre and halves the step each time. There is at most one run at each step through a specified centre. The reflected assertion holds on the left.

Suppose $s\ge8$. Take $x$ to be the lower median and $y$ its successor. Since $D=0$, every point to the right of $y$ has its reflection across $y$ in $S$. Thus its distance from $y$ is one of the steps just listed. There are at least three such points. In particular $y+h,y+2h,y+4h$ occur but $y+3h,y+6h$ do not.

* If $s$ is even, apply the same argument reflected with median $y$ to obtain $x-4h\in S$. Reflection across $x$ gives $x+4h=y+3h\in S$, impossible.
* If $s$ is odd, symmetry about $x$ follows from $D=0$. Hence $x\pm h,x\pm3h,x\pm5h$ form a maximal six-term run at step $2h$, since $x\pm7h$ are absent. Its centres straddle $x$ and both outward directions are available, impossible by equality.

So $s\le7$. For these small sizes a reached run straddling $x$ and omitting it requires a seven-term source centred at $x$, which already exhausts $S$.

For $s=7$, both neighbours have count two. If there is no such seven-term source, the run at step $2h$ with centre $y$ must come from going right. Thus on the right we must have a parent of step $h$ with $x=a+2h$, hence containing $x-2h,\ldots,x+3h$ in steps of $h$. On the left the reflected assertion holds with step $k$ equal to the preceding gap. The right parent implies $k\le h$ and the left parent gives $h\le k$. Their union is a seven-term AP. For $s=6$, if $S$ is not an AP there is no six-term run, and for smaller sizes none exists either. In that situation all runs are short, so every run has centre $x$. Each neighbouring centre can belong to at most one run, ruling out $s=6$. For $s=4,5$ the interior centres then belong to the run through the middle adjacent centres, with the two adjacent gaps at the middle equal when $s=5$ by the same two inequalities. This forces the whole AP. For $s\le3$ the assertion follows directly. Conversely direct substitution gives zero on APs of lengths one through seven.

### A gap above zero

Suppose $s\ge9$ and $G(S)\le1$. For **either** choice of median $x$ the preceding count gives
$$
 G(S)= D+\big(D-(M-f_j)\big)+(b-f_j).
$$
Every summand is nonnegative. Make one permitted continuation choice for every long run, including those outside the chains already used. The resulting directed graph is a disjoint union of paths since each run has at most one parent, steps strictly increase, and each long run has one child. There are $b$ starting runs, one for each short terminal run. The $f_j$ runs centred at $x$ are among the starts. Thus at most one extra start occurs.

For the immediate neighbour $y$ on either side of $x$, following parents back preserves $y$ as centre just as in the equality proof. Consequently the steps at $y$ come from doubling the adjacent gap, or doubling the step of the single extra start if that start has centre $y$. In particular if the extra start is absent the steps at $y$ are successive powers of two times the gap.

**Even size.** Put $s=2m$ with $m\ge5$. The two possible medians force $D=0$, since $D=1$ would require the whole deficit at each median. Translate and rescale the medians to $0,1$. Reflection at 0 sends all negative points into the set, and reflection at 1 sends all points above 1 into the set. Thus every point is integral in these coordinates. Indeed a point above 2 gives the point two units lower by these reflections, and a point in $(1,2)$ would reflect into $(0,1)$. Negative points reduce to the positive case. In particular the even points above 1 are an initial segment of $2,4,6,\ldots$.

Choose median 0. The distances of all points above 1 from 1 are steps centred at 1. At most two of these distances are odd, since each doubling sequence of integer steps contains at most one odd number. Thus at most two even points lie above 1, namely among $2,4$. Choosing median 1 and reflecting the argument shows that the negative odd points are among $-1,-3$. Every odd point above 1 reflects at 1 to one of these, so is among $3,5$. There are at least four points above 1, hence exactly four. By reflection of this whole argument the negative points are $-4,-3,-2,-1$. This gives a ten-term AP, with $G=3$.

**Odd size.** Take median 0. If $D=1$, there is no extra start and all nonmedian ranks attain their reflection bounds. Write $h,-k$ for the neighbours of 0 with $h,k>0$. At $h$ the steps include $h,2h,4h$ since there are at least three points to its right. Reflection at $h$ with step $2h$ gives $-h\in S$, so $k\le h$. Likewise $h\le k$. The steps at both neighbours are the same successive powers of two times $h$. They account for all points beyond these neighbours, forcing symmetry about 0, contrary to a median deficit.

Now $D=0$, so symmetry holds. Let the neighbours be $\pm h$. If the extra start has both as centres its step must be $2h$, since it cannot have 0 as centre. All steps at $h$ then arise by doubling $h$ or $2h$. They include $2h$ and $4h$ since there are at least three distinct steps and each chain supplies every intermediate doubling. Hence $\pm h,\pm3h,\pm5h$ form a maximal six-term run at step $2h$, as $7h$ would require step $6h$ at $h$. This is the extra start. Both outward directions are available and the unchosen child must itself be a start by uniqueness of its possible parent. This would give two extra starts.

Thus at least one neighbour has only chains from the median. By symmetry the steps on both sides are successive powers of two from $h$, including $h,2h,4h$. Every point is a multiple of $h$. Now $-h,2h,5h$ form a maximal short run at step $3h$, as $-4h,8h$ are absent. It and its reflection cannot have parents since no step $3h/2$ occurs. Neither has centre 0, giving two extra starts. This proves the gap.

## Incidence and endpoint sums

For $j\ge1$, let $T_j$ be the member-by-$j$-term-AP containment matrix, taking all points at $j=1$ and just the shadow at $j=2$. Suppose case 5 is absent. Distinct intersections are APs of length at most eight. The graph joining members with eight-point intersections is a union of cliques, since a shortest path between nonadjacent vertices in a component would exhibit a forbidden two-edge path. Since $1-|S|+\binom{|S|}{2}=\binom{|S|-1}{2}$ for nonempty $S$,
$$
 (G(A\cap B))_{A,B\in F}=\mathbf1\mathbf1^t+T_2T_2^t+T_7T_7^t
 -T_1T_1^t-T_3T_3^t-T_4T_4^t-T_6T_6^t.
$$
If $|F|>|P|+1$, choose a nonzero real vector $z$ orthogonal to the constant and pair columns.

This matrix is positive semidefinite. On isolated vertices it has nonnegative diagonal. Each nontrivial clique gives an all-ones block, since an eight-term AP has $G=1$, plus diagonal $G(A)-1\ge0$. In a vector of zero quadratic form the clique coefficients must sum to zero. Only members of size eight can have nonzero coefficient there, by the gap above. Two different members of size eight cannot meet in eight points, so the entire clique has zero coefficients. On isolated vertices only APs of length at most seven can survive.

Assume configurations 1 and 6 are also absent. For each covered seven-term window $W$ choose a missing trace in the displayed order, first the sparse triple (type X), then the sparse four-term progression (type Y), then $[0,5]$ before $[1,6]$ (type T). Each such trace is a maximal proper AP subset of $W$. Indeed for the first two the endpoints are fixed and the step is prime in the normalized coordinates. For a trim there is just one point to add. Every member meets $W$ in an AP or the empty set, by intersecting with a member covering $W$ and then with $W$. Thus the negative column for the chosen subset equals the positive column for $W$. Choices are distinct. This is immediate from endpoints for X and Y. Two different windows choosing the same trim would have to be consecutive translates. A member covering one would cover both, giving eight consecutive terms. Both sparse traces occur on each window by the priority rule. The left window chose $[1,6]$ so its $[0,5]$ occurs. This would give case 6.

Cancel these equal columns in the outer-product identity. Applying $z$ on both sides proves that all remaining negative column sums vanish and $z$ is supported entirely on AP members. This also holds when there are no seven-term windows, without any choices. Extend $z$ by zero on absent APs. The coefficient of a seven-term member $W$ will be written $w(W)$. Its column sum is exactly $w(W)$, since longer AP members have zero coefficient by the diagonal estimate and an AP of the same size containing it equals it.

For a pair of integers $u<v$ and $1\le q\le6$, let $H_q(u,v)$ be the sum of the coefficients of AP members containing this pair with exact step $(v-u)/q$, zero for nonintegral step. In particular $H_6$ equals the coefficient of the seven-term window with those endpoints. A triple column with these endpoints has sum $H_2+H_4+H_6$, a four-term column has sum $H_3+H_6$, and a six-term column has sum $H_5$. This follows by divisibility of the number of gaps. The pair sum is $\sum_q H_q=0$.

Write $w_X,w_Y,w_T$ for $H_6$ restricted to the corresponding type at these endpoints, zero if absent. Write $L$ for the coefficient of the window choosing this pair's six-term progression as its missing trim, or zero if none. The equations are
$$
 H_5=L,\qquad H_3=-w_X-w_T,\qquad H_2+H_4=-w_Y-w_T,\qquad H_1=w_T-L. \tag{1}
$$
They hold also at gaps missing the relevant divisors, with zero terms as specified.

For fixed $e>0$ use $h_i(a)=H_i(a,a+ie)$, suppressing $e$. For $1\le q\le6$, the actual coefficient of the progression from $a$ to $a+qe$ at step $e$ is
$$
 z([a,a+qe]_e)=h_q(a)-h_{q+1}(a-e)-h_{q+1}(a)+h_{q+2}(a-e), \tag{2}
$$
taking $h_i=0$ above six. This is inclusion-exclusion on extension at the two endpoints.

### The case of zero seven-term coefficients, allowing pair members

If every $w$ is zero, (1) gives $H_1=H_3=H_5=H_6=0$ and $H_2=-H_4$. Formula (2) first kills six-term members and identifies $H_4$ with the actual five-term coefficient. For step $e$, write $b_e(x)=H_2(x-e,x+e)$. A pair $\{x,x+e\}$ has coefficient $-b_e(x)-b_e(x+e)$. If $b_e$ has nonempty support with least and greatest elements $u,v$, the pairs $\{u-e,u\},\{v,v+e\}$ belong to $F$. They would be disjoint unless $u=v$. Hence each supported five-term step $d=e/2$ has just one centre $c$, with both pairs $\{c-2d,c\},\{c,c+2d\}$ present.

Take the least supported five-term step $d$. Its middle triple has nonzero coefficient by (2) since $H_2(c-d,c+d)=0$ by minimality and $H_4(c-2d,c+2d)\ne0$. An avoider of $c$ has to contain both extremes of this five-term member. Its trace cannot include either interior neighbour without containing $c$. It therefore misses the middle triple, a contradiction. With no five-term support all sums vanish and (2) kills every coefficient. Singletons are impossible by nonstarredness. Thus at least one seven-term coefficient must be nonzero. In fact **each window with nonzero coefficient realizes exactly three traces from the list**. If two were missing, the unchosen one would also have column sum $w(W)\ne0$. It cannot be selected for another window. For a sparse trace the endpoints determine the window, and for a trim this would require a member covering two adjacent windows. The member $W$ itself covers just one and contains the trim, making that choice for a neighbour impossible. Hence the unchosen column has zero sum, a contradiction. Together with cases 1, 5, 6 this proves Theorem 1.

### No pair members

Assume now that no pair is a member. At any fixed $e$, (2) at $q=1$ gives
$$
 h_1(a)+h_3(a-e)=h_2(a-e)+h_2(a). \tag{3}
$$
On each residue class modulo $e$ the alternating sum of the left side vanishes by telescoping, since the right side has finite support. In particular a single nonzero contribution in such a class is impossible.

**A trim is used with nonzero coefficient.** Choose such a type T window of largest step $d$, starting at $u$. At gap $e=6d$, (1) gives $h_1(u)=w(W)$, since a trim contribution there would come from a larger type T step $6d/5$. The same holds throughout this gap. A nonzero $h_3(a-e)$ in the same residue class as $u$ requires a seven-term member of step $3d$ starting at $a-e\equiv u\pmod{6d}$. This gives case 2. The two members intersect, and both spans have boundaries in the same residue modulo $6d$, so the stated geometric description follows.

By (3), in the absence of case 2 another type T coefficient at step $d$ must appear in this residue class. Its window and the first must touch at one endpoint, by intersection. Write the two windows as $[x-6d,x]_d,[x,x+6d]_d$. Each outer trim, the one omitting $x$, cannot itself be a member. For the left window its outer trim has column sum equal to the weight of the window, since a second seven-term member extending that trim to the left would miss the right window. Hence the outer trim must be its selected column, by uniqueness of a selected trim and the fact that any other window selecting it would have to be covered together with the first. Likewise on the right. At the two outer trim endpoint pairs (1) now forces nonzero $H_1$, since a seven-term member with either such span would miss the other window. But supported APs of step $5d$ would then occur at starts $x-6d$ and $x+d$ modulo $5d$, which are different residues. Such members cannot meet. This excludes touching type T windows.

**Only sparse choices carry nonzero coefficients.** Here $H_1=H_5=0$. If some $w_X\ne0$, take $e=2d$ for its step $d$. In (3), $h_3(a-e)$ is minus the weight of a type X window centred at $a+e/2$. Equation (3) implies that $b_e(x)=h_2(x-e)$ is nonzero somewhere. Moreover, the zero point-column sum at every $x$ implies
$$
 \sum_{e>0} b_e(x)=0.
$$
Indeed among members of step $e$ containing $x$, count those extending to the left or right by inclusion-exclusion. Their sum is $H_1(x-e,x)+H_1(x,x+e)-b_e(x)$. There are no singletons. At a point $x$ with $b_e(x)\ne0$ there must be a different step $e'$ with $b_{e'}(x)\ne0$. For each step, in the residue of $x$ take the first and last nonzero $b$ positions $p\le x\le q$. Equation (3) forces type X windows with centres $p-e/2$ and $q+e/2$. Their starts differ by a positive multiple of $e$, at most $3e$ since the members meet. This proves case 3.

Finally if only type Y carries nonzero weights, (3) forces every $H_2=0$ by finite support. Take a nonzero window of largest step $d$. At its endpoints $H_4=-w_Y\ne0$. Formula (2) gives a five-term member of step $3d/2$ there, because $H_5=0$ and the possible seven-term extension would have larger step. This gives case 4 and completes the proof of Theorem 2.


### Forced members in case 4

In the last branch of the pair-free proof there is extra information. Let $W$ be the seven-term member of largest nonzero step $d$ chosen there, and $V$ its five-term partner with the same endpoints. The following are all members.

* Both progressions $W,V$.
* Both one-end trims of each progression.
* The middle triple of $V$.

The middle five terms of $W$ are also a member unless $6\mid d$. In the exceptional event of cancellation there must be another seven-term member with the same centre and step $2d/3$.

To see this, every nonzero seven-term window of step $d$ has an actual five-term partner at step $3d/2$, by the same maximality argument. Two such windows cannot have starts differing by $d$ because the partners would lie in disjoint residues modulo $3d/2$. Nor can the partners have starts differing by $3d/2$ because the original windows would then lie in disjoint residues modulo $d$. Thus in (2) the one-end trims have a single nonzero contribution, using $H_3=H_5=0$. For the middle triple of $V$, (2) gives the nonzero $H_4$ since $H_2=H_3=0$. For the middle five terms of $W$, the only possible cancellation of $w(W)$ comes from $H_4$ at the endpoints of that middle progression. By (1) and $H_2=0$ it requires a nonzero seven-term window with exactly these endpoints, of step $2d/3$. The step $d$ is already even since $3d/2$ is integral.

On boards of size at most 36 the exceptional step would require span at least 36, so all eight members are forced in this branch. In particular for $13\le n\le16$ and no pairs, if no eight-term AP is covered, the alternatives are a seven-term window with all four traces or the eight members on a span of twelve. The latter configuration is realized below.

## When pairs are allowed

Without the assumption excluding pairs, cases 1–6 still suffice after adding these two possibilities.

7. A seven-term member $W$ of step $d$ realizes both sparse traces and exactly one trim. A pair member of gap $6d$ contains one or both endpoints of $W$.
8. A seven-term member $W$ of step $d$ lacks the sparse triple but realizes the other three traces. Either there is a pair member of gap $2d$ meeting the sparse four-term trace of $W$, or a second such seven-term member at step $d$ starts $2d,4d$ or $6d$ away.

Here are the modifications to the proof. For each $e$ the left side of (3) equals the right side **plus** $z(\{a,a+e\})$. In the trim case an additional nonzero term in the alternating sum is therefore a pair in the residue of $u$ modulo $6d$, necessarily meeting $W$, which gives case 7. The other terms are handled as before, including the two outer trims. If only sparse choices carry nonzero weights and $w_X\ne0$, alternate at gap $2d$ in the residue of its window start. There must be a pair of that gap in this residue meeting the window or a second nonzero X window in the residue. This gives case 8.

It remains to handle the case where all nonzero seven-term weights have type Y. Again $H_1=H_3=H_5=0$. The extreme-pair argument after (2) implies that whenever $b_e(c)\ne0$ the two pairs $\{c-e,c\},\{c,c+e\}$ are members. Choose a window $W$ of largest nonzero step $d$, centred at $c$. At its endpoints $H_4$ is the coefficient of the corresponding five-term AP if it exists, by (2) and maximality of the step. If nonzero this gives case 4. Otherwise $b_{3d}(c)=-w(W)\ne0$ by (1).

An avoider of $c$ must therefore contain both extremes of $W$. Its trace can only be those two extremes. Indeed, the possible numbers of gaps between the extremes divide six, the centre is absent, and the sparse four-term trace is missing. No member can be contained in the interior of $W$. In particular the central five-term and three-term progressions at step $d$ have coefficient zero. By (2) these two equations are
$$
 0=h_4(c-2d)+w(W),\qquad 0=b_d(c)+h_4(c-2d),
$$
where $h$ is taken at step $d$. Thus $b_d(c)\ne0$, forcing the two pairs from $c$ to $c\pm d$. The same avoider misses them, a contradiction. This proves the extension.

## Why full row rank cannot settle case 4

Here is an example already on thirteen points, indexed from 0 to 12. Put
$$
 U=\{0,2,4,6,8,10,12\},\quad V=\{0,3,6,9,12\},
 \qquad Q=\{2,3,4,6,9\}.
$$
Take $U,V$ and their three trims each, deleting 0, 12 or both. Add all ten triples of $Q$. All eight progressions contain 6. Each meets $Q$ either in $\{2,4,6\}$ or in $\{3,6,9\}$, so every triple meets it in an AP. Distinct triples meet in one or two points. Every ground pair misses some triple of $Q$, so the transversal graph is empty.

On either group of four progressions, coefficients $1,-1,-1,1$ sum to zero and give only the endpoint pair $\{0,12\}$ in pair incidence. Subtracting the two combinations gives a nonzero dependence even after adjoining the constant column. The only covered seven-term AP is $U$, whose sparse four-term trace is absent. Thus case 4 occurs without any of cases 1–3, 5 or 6 and is a genuine obstruction to this rank argument. This family has 18 members and only 32 covered pairs, so it satisfies the pair-shadow inequality with room to spare. This adapts the [earlier fifteen-point construction](../InducedPaths/Proof.md) to two shorter progressions.

## Scope and checks

The proof is purely combinatorial and linear algebraic. The separate [check script](check_diagonal.py) tests the diagonal formula, continuation rules, uniqueness of parents and equality constraints on 80 intervals and 1,500 deterministic sample sets. It does not search for extremal families.

A large intersection and a large covered progression are different hypotheses. The new restriction on exact traces allows arbitrarily long members, and even eight-point intersections when their graph is a union of cliques. Neither the occurrence of these traces nor the existence of the two longer members with the same endpoints has been shown to contradict near-extremal cardinality. The interval $13\le n\le819$ remains open in this investigation.
