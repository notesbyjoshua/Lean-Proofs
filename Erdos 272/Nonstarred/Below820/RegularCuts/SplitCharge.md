# Counting crooked rows across a cut with no overlap

Use a nonstarred family of distinct nonempty subsets of $[n]$ with nonempty AP intersections between different rows. A crooked row is a non-AP. Call a cut regular if all rows have AP or empty traces on both sides. This argument needs no interval common to the two sides.

**Theorem with scalar checks.** In any violation of $|F|\le1+\binom n2$ for $n\ge13$, the following lower bounds hold for every regular cut. The numbers on the right count distinct crooked rows with at most the specified number of sites on **at least one** side.

| Range of cuts | Smaller trace at most | Count strictly above |
|---|---:|---:|
| Both sides at least $7n/20$ | 5 | $n^2/750$ |
| Any | 6 | $n^2/222$ |
| Any | 7 | $n^2/56$ |

In particular the target holds for a balanced regular cut if every crooked row has at least six sites on each side, or if at most $\lfloor n^2/750\rfloor$ rows fail that condition. These are conditions on traces. Rows short on one side can be long on the other. For an arbitrary cut, the same lower bounds hold if the counted list also includes all crooked rows with an irregular trace. This last formulation follows because only the rows being upper-bounded need regular traces.

For $n=100$ split equally, the three lower bounds from the actual formulas are 75, 272 and 433. For $n=700$ they are 5,453, 13,117 and 18,205. These are nested lists. The analogous calculation for smaller trace at most four gives $-155$ and $-7{,}132$ respectively, so it proves nothing in those two tests.

## Sharing the cost of a row

Count only crooked rows with AP traces on both sides, each of size at least $k$, where $k\ge3$. For one orientation put the side of size $b$ first and denote the opposite size by $N$. Reflect when necessary. A row has trace lengths $l,t$ in this order. Give each of its $l-1$ consecutive edges on the first side weight
$$
 w(l,t)=\frac{l}{l(l-1)+t(t-1)}.
$$
Use the reflected formula on the other side. The total is exactly one. Two inequalities are useful:
$$
 w(l,t)\le\frac1{2(t-1)},\qquad
 (l-1)w(l,t)\le W(q)=\frac{q(q-1)}{q(q-1)+k(k-1)}\quad(l\le q).
$$
The first follows by $(l-t)(l-t+1)\ge0$ for integers. Define $W(q)=0$ for $q<k$ when using it as the price of a trace confined to $q$ sites.

### Repeated points on the opposite side

Fix step $d$ on the first side. Its residue lines are ordered by increasing position. A group is any subcollection using a common consecutive edge of one line. An opposite point repeated in a group forces continuation of that grid in each of the sharing rows, since the whole intersection has step $d$. In particular both first traces reach the terminal site of the line. Write $z$ for the next site at step $d$, just across the cut.

We sharpen [the earlier exception estimate](Pivot.md#sharpening-for-a-single-cut). In this orientation set aside rows that reach the terminal site and contain $z,z+d$ with opposite pitch $e>1$. Such an $e$ is a proper divisor of $d$, since $e=d$ would give a genuine row. For a fixed line and $e$ there is at most one such row. Two would share the terminal edge and $z+e$, which is off the grid.

For fixed $d,e$ the exceptions on **different** lines must meet on the opposite side. Thus their values of $z$ have a single residue modulo $e$. The eligible $z$ form an initial segment of the opposite side of size at most
$$
 r=\min\{d,N,b-(k-1)d\}
$$
by requiring room for $k$ sites on the first side. Therefore at most
$$ E_d=\sum_{1<e<d,\ e\mid d}\lceil r/e\rceil $$
rows need setting aside. The case $e=1$ can stay. A repeated point beyond $z$ would force two rows with $z,z+d$, both having $e=1$ after the deletion, impossible by uniqueness on that line. Hence the only repeated opposite point of a remaining group can be $z$ itself. Every member uses at least $k-1$ private opposite points, so a group has size at most $H=\lfloor N/(k-1)\rfloor$.

Each exception costs at most $W(\lceil b/d\rceil)$ in this orientation. Only this side's share is being charged. No consistency of the exception lists across orientations is needed.

### Pivot and the weight at an edge

After setting aside the exceptions call a group of size $h$ large if **two or more** of its rows have $t<h$. The unions of first traces of any two large groups at pitch $d$ must meet. Otherwise take the smaller group. At least two rows in it have too few opposite sites to hit all the opposite traces of the larger group unless both use the larger group's repeated point. A point repeated in both groups forces both groups to use the same terminal site on the first side, contradicting disjointness.

Each union is an interval on a residue line. Hence if there are large groups, their unions share one pivot. When counting rows that avoid the pivot, any edge with $h$ owners has at most one with $t<h$. This uses arbitrary subcollections in the definition of a group. For $h\ge2$ all but that possible exception together contribute at most $(h-1)/(2(h-1))=1/2$. Thus the total weight at an edge away from the pivot is bounded by
$$
 A=\frac{\min(H,k)}{2(k-1)}.
$$
Here each individual weight is at most $1/(2(k-1))$, also covering $h\le1$. The same estimate holds everywhere if no large group exists.

On a line of $q$ sites with the pivot at position $i$, rows through the pivot cost at most
$$
 H\max\{W(q), W(i)+W(q+1-i)\}.
$$
Indeed, if $z'$ rows use both incident edges, each side has at most $H-z'$ others using just that incident edge. Their traces are confined to that side including the pivot. The bound follows by maximizing the affine expression in $z'$. At an endpoint just one incident edge is available, and the same upper bound holds.

Let $S(q)=(q-1)A$ for $q\ge k$ and zero otherwise. Starting with $S$ for every line, add only the largest positive correction over possible pivot lines and positions,
$$
 S(i-1)+S(q-i)+H\max\{W(q),W(i)+W(q+1-i)\}-S(q).
$$
There are at most two line lengths, $\lfloor b/d\rfloor$ and $\lceil b/d\rceil$. One may always use the simpler price of $H/(2(k-1))$ per eligible edge instead. Add the exception cost once at this pitch. Sum over $1\le d\le(b-1)/(k-1)$ and both orientations. The floor of this total gives an upper bound $B$ on the number of counted rows.

## Pair members and the final inequality

Assume a violation. The [two-site theorem](TwoSites.md) removes the six longest ordinary placements. For a pivot at 1, 2, $n-1$ or $n$ the bound $2(n-1)$ suffices even at 13. Thus after allowing all genuine rows of size at least three, the pairs and crooked rows together must number at least
$$
 R=\binom n2+2+6-\sum_{2d<n}\left(\left\lfloor
 (2+\lfloor(n-1)/d\rfloor)^2/4\right\rfloor-3\right).
$$
The standard pitch count is [proved here](FourSites.md#size-and-pitch). No singleton member is possible. The pair count is at most $p_*=n-1-\lfloor(3n+2)/10\rfloor$ by [near-star](../../SharperNearStar.md) and the star or triangle alternative.

If at most one pair occurs, pairs and counted rows together cost at most $1+B$. Otherwise the pairs form a star by [the four-site consequence](FourSites.md#a-common-centre-for-pairs-with-at-most-one-miss). Write $p$ for their number and $c$ for their centre. All crooked rows missing $c$ contain every leaf. If there are at least two such rows their common intersection is an AP containing the $p$ leaves, by intersecting their AP traces on any one of them. [Jain on the board omitting the centre](../../Cutoff820/AllOrders/Jain.lean#L28) gives at most $n-1-p$ of them. This allowance also covers zero or one, since $p\le p_*\le n-2$.

To bound counted rows through $c$, let $b$ be the size of its side. At pitch $d$ only one line is used there. Its traces through $c$ use one of two incident edges, and at most one direction is possible if $b<1+2(k-1)d$. Before any exceptions are removed, a row in an edge group with opposite length $t$ has at least $\lfloor t/2\rfloor$ private opposite points. If there are two or more repeated ones, its opposite pitch is a proper divisor of $d$ by the continuation through $z,z+d$, so at most every second point is on the repeated grid. If there are fewer, the bound is immediate. This gives the root price
$$
 P(b,N)=\left(\lfloor(b-1)/(k-1)\rfloor+
 \lfloor(b-1)/(2k-2)\rfloor\right)\lfloor N/\lfloor k/2\rfloor\rfloor .
$$
Consequently the number of remaining crooked rows is at least
$$
 R-\max\{1+B,\min(p_*+B,n-1+\max(P(b,N),P(N,b)))\}.
$$
If either side has fewer than $k$ sites simply use $R-p_*$. This proof allows all rows outside the tested list to be irregular.

## Replay

Run `python3 -B split_charge.py` here. The [integer checker](split_charge.py) rounds $A,W$ upwards to multiples of $10^{-6}$. The line correction subtracts the same rounded baseline already included, so every candidate pivot price after cancellation is still rounded upwards. Reflection reduces the cut positions by half. No APs or families are enumerated.

| $k$ | Order and cut comparisons | Smallest ratio of the resulting lower bound to $n^2$ |
|---:|---:|---:|
|6|43,229|$20/121^2$ at cut 43|
|7|143,226|$2594/757^2$ at cut 49|
|8|143,226|$10294/757^2$ at cut 63|

The comparisons start at 13 and stop at 757. The [written tail](../LowerCutoff.md) excludes violations above this range. The result still allows a counterexample with many rows using one through five sites on the shorter trace. Pairwise contacts of these traces with the long opposite traces remain to be controlled.
