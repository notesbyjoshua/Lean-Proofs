# Regular intervals and separated defects

For the stronger thresholds see [the updated table](SharedLines.md). The original estimates below are used for the higher orders.

This is a written proof with finite arithmetic checks. Write $D=1+\binom n2$. A family consists of distinct nonempty sets on $[n]$ with empty common intersection and nonempty AP intersections between distinct members. A row means a member, ordinary means an interval, genuine means an AP and crooked means a non-AP. An interval is **regular** if every row has empty or AP trace there. Any covered interval is regular by taking intersections with its owner. Every subinterval of a regular interval is regular.

**Result.** Each entry is a sufficient lower bound on $n$ for $|F|\le D$. The board $I$ is a regular interval of length $N=n-b$. Column one requires it at an endpoint. Column two also requires its complement to be regular. Column three allows the board anywhere, with neither exterior part required regular.

| $b$ | Endpoint | Both parts regular | Any position |
|---:|---:|---:|---:|
|1|13|13|13|
|2|78|78|104|
|3|134|134|158|
|4|202|194|227|
|5|284|254|304|
|6|380|296|398|
|7|482|354|495|
|8|590|402|616|
|9|723|458|765|
|10| |506| |
|11| |562| |
|12| |606| |
|13| |663| |
|14| |710| |
|15| |770| |
|16| |818| |

For $b=1$ the [endpoint proof](Endpoint.md) supplies orders 13–46. The other checks run through 819, after which [exact_cutoff_820](../../Cutoff820/Main.lean) applies without any regularity hypothesis. We do not use the written cutoff of 758 as an input.

## Matching and stock

Write $W=[n]\setminus I$, the exterior. Class $j$ consists of rows whose exterior trace is exactly $\{j\}$. Choose $i$ supporting a shortest board trace among all these classes, of length $t$. Singleton members are impossible. Thus if any class exists, every board-empty row contains $i$. If there are no classes and every row meets the board, choose any $i\in W$. The case of no classes and a board-empty row is handled below.

Take an omitter of $i$ with shortest board trace $B$, $s=|B|\ge1$. This minimizes **trace length**. For $s>\lceil N/2\rceil$ every omitter trace is an ordinary interval, and two such traces overlap in at least two consecutive points. Thus their full intersection is an ordinary interval. We use [O’Keefe v1, Proposition 23.1, p. 173](https://zenodo.org/records/25211062/files/Erdos272-v1.pdf#page=173) here. The point has at least one omitter by nonstarredness, as required. For $b=1$ the elementary argument in the endpoint proof suffices instead.

For $s\le\lceil N/2\rceil$ the class-$i$ crooked rows can be matched to distinct consecutive pairs of their traces incident to $B$. Every such trace meets $B$. Indeed an edge of gap $d$ shared by two rows of this class forces their intersection to have step $d$, since no intervening point occurs. The trace of each has step $d$ and must extend all the way to the site next to $i$ on this grid. Both rows would be APs. This also permits matching the genuine triples of class $i$ to their board pairs.

For each board-only interval row internal to $I$, reserve the immediately enclosing pair. No matched pair is reserved since the matching row would miss that interval. Boundary intervals and class-$i$ pairs together cost at most $N+1$, by the $[u,v]$ count in the endpoint proof. If there are no board-only intervals there are at most $N$ such pairs. The reserved pairs straddle a common point of the board-only interval rows. Among the $N-s$ sites outside $B$ there are therefore at most $\lfloor(N-s)^2/4\rfloor$ reservations. The available count after the payments so far is at least
$$
 L(N-s)+(b-1)N+\binom b2,\qquad L(m)=\binom m2-\lfloor m^2/4\rfloor. \tag{1}
$$

### Sharper secondary count

A secondary crooked row in class $j\ne i$ meets the chosen primary trace of length $t$. At $t\le2$ there are at most $2N-3$ incident pairs for that class. For $t\ge3$, fix one test site $x$. At step $d$, at most two traces of this class through $x$ are possible, by the disjointness of consecutive edges. If there are two, they go in opposite directions from $x$, each spanning at least $(t-1)d$ since $t$ is globally minimal among singleton-exterior classes. The first trace needs $(t-1)d\le N-1$ and a second needs $2(t-1)d\le N-1$. Summing over test sites gives at most
$$
 t\left(\left\lfloor\frac{N-1}{t-1}\right\rfloor+
 \left\lfloor\frac{N-1}{2(t-1)}\right\rfloor\right)\le9(N-1)/4.
$$
Every secondary trace also has at least $s$ sites. For $s\ge2$ its $s-1$ or more edges give the further per-class cap
$$
 \sum_{d=1}^{\lfloor(N-1)/(s-1)\rfloor}\lfloor(N-d)/(s-1)\rfloor.
$$
Use the smaller applicable cap $R$. Allow $(b-1)R$ in total. A remaining pair that is neither exterior-only nor in class $i$ forces $s\le2$. If it is board-only then every secondary trace meets it. If it belongs to a secondary class then $t=1$. Thus when $s\le2$ increase the allowance to the larger of its value and $(b-1)(2N-3)+n-1$ since intersecting pairs are a star or triangle. For $b=1$ use only $N-1$ if $s=2$ and zero otherwise, as all remaining pairs lie on the board.

### Genuine rows

Write $S(q,k)=\sum_{h=k}^q\min(h,q+1-h)$. Rows of a fixed step are intervals through a common pivot on one residue line. For each $2\le d\le(n-1)/2$ set $q=1+\lfloor(n-1)/d\rfloor$ and allow
$$
 C_d(s)=S(q,\max(3,s))+(\min(s-2,q-1)-2)_+.
$$
The first term covers **all** genuine rows of that pitch of size at least $\max(3,s)$. Any shorter row of size at least three must contain $i$. With just one exterior site it is determined by its step and size, and triples through $i$ have already been matched. The second term covers sizes 4 through $s-1$. Allow $N-1$ ordinary rows using a single exterior site and at least two board sites per nonempty exterior side.

For exterior-only genuine rows lying in one side, use
$$
 P_b+S(b,3)+\sum_{d=2}^{\lfloor(b-1)/2\rfloor} S(1+\lfloor(b-1)/d\rfloor,3),\qquad
 P_b=\min\{\binom b2,\max(b-1,3)\}.
$$
This also pays for all exterior-only pairs. Two opposite sides cannot both have a row wholly within them. Denote by $J_b$ the positive part of this bound minus $\binom b2$. This corrects the endpoint-count step in the handoff. APs with the same endpoints can have different steps. On five sites the four pairs containing 3, the six intervals of size at least three, and $\{1,3,5\}$ are 11 pairwise intersecting APs, exceeding ten. This is a local obstruction to the proposed accounting, not a nonstarred counterexample.

## Rows with at least two exterior sites

The following bounds give the **extra** amount $E$ needed for these rows beyond $(b-1)N+\binom b2+J_b$ and the genuine stock already paid. Use $E=0$ at $b=1$.

**A regular middle interval.** List exterior sites in increasing order and group crooked rows by their first two exterior sites, with second index $j$. The earlier $j-2$ unchosen exterior sites are absent. [Jain on retained sites](../../Cutoff820/AllOrders/Jain.lean#L28) gives at most $n-j$ such rows per pair. Summing gives
$$ A_0=\binom b2 N+\binom b3. $$
Write $a,c$ for the sizes of the two exterior pieces, $a+c=b$. For genuine rows hitting the board and using at least two sites from just one side, step one costs at most $((a-1)_++(c-1)_+)N$. For a nonunit step, count starts from the left or ends from the right within the actual residue. There are at most $\lfloor(b-1)/d\rfloor$ choices allowing two sites on the selected side. The board end has at most $\lceil N/d\rceil$ choices and only sizes 3 through $s-1$ remain. This costs
$$
 G=\sum_{d=2}^{b-1}\lfloor(b-1)/d\rfloor\min(\lceil N/d\rceil,(s-3)_+).
$$
If both exterior sides occur, the endpoints of a genuine row determine a gap $N+1\le g\le n-1$. There are at most $\tau(g)$ possible steps, including step one. This includes rows skipping the board entirely. Thus use
$$ E=A_0+G+\lfloor b^2/4\rfloor\max_{N<g<n}\tau(g). $$
For a single exterior side use just $A_0+G$. All these counts include the possibility that an additional previous payment was made for the same genuine row. No pair slot is being spent twice.

**One exterior side.** Place the wing at the left. In a group with last wing sites $x<y$ set $d=y-x$. A shared site forces the entire intervening continuation in steps $d$ since the pair is consecutive. Any crooked row must have an offending board site or an offending site before $x$, with an absent intervening term or wrong residue. Otherwise it would be an AP. Such a site is private within this group. Charge one per crooked row. Genuine rows reaching the board charge their last board site. These sites cannot collide with the private sites. Multiple genuine rows with the same last site differ only by their left extensions. For pitch $d$, $b-d<y\le b$ and there are at most $(\lfloor(y-1)/d\rfloor-1)_+$ extra starts per board end. Summing over this range gives $(b-2d)_+$. Subtracting $(b-1)N$ yields the alternative
$$
 E_1=\binom{b-1}2 N+\binom b3+
 \sum_{1\le d<b/2}(b-2d)\lceil N/d\rceil .
$$
Use $E=\min(E_1,A_0+G)$.

**Both parts regular.** Each crooked row with at least two wing sites now meets the board. For a fixed consecutive wing pair of gap $d$ a shared board site forces continuation in steps $d$ from that pair. Every crooked row has at least one private board site in this group. Indeed if all were shared, the continuation to the last one together with the regular wing trace would make the whole row an AP.

For a last wing pair $j-d,j$, put $z=j+d$. Set aside rows with $z$ on the board and both $z,z+d$ present. Their board step is a proper divisor $h$ of $d$ since step $d$ would make the row genuine. For each $h$ at most one is possible because $z+h$ cannot be shared. The exceptional cost is therefore
$$ T=\sum_{d=1}^{b-1}(b-d)(\tau(d)-1). $$
For example $\{1,7,13,15,17,19\}$ and $\{1,7,13,16,19\}$ at cut 7 share both 13 and 19. The exception is essential. After removing these rows all board sites except possibly $z$ are private within the group.

For two subgroups of sizes $p,q>1$ with distinct last wing pairs at the same step and disjoint wing traces across groups, the exceptional sites differ. Discard at most one row of the second subgroup using the first exceptional site. Each remaining row must hit $p$ disjoint private portions in the first group, hence uses at least $p-1$ private board sites of its own. Thus $(p-1)(q-1)\le N$.

Set $r=1+\lfloor\sqrt N\rfloor$. Remove up to $r$ rows with largest first wing sites per group. Surviving groups of a step must lie on one residue by the product bound applied before trimming. The surviving wing intervals on that line have a common point. Otherwise a survivor with largest first site and its $r$ removed companions would be disjoint in the wing from the whole group with smallest surviving last site. This again contradicts the product bound. Every survivor uses an edge at the common point, with two possible directions, only one when $2d>b-1$. Board privacy at a fixed edge gives the further cap
$$ U=(b-1+\lfloor(b-1)/2\rfloor)N+\binom b2r+T. $$
Use $E=\min(E_1,\min(A_0,U)+G)$.

If there are no singleton-exterior classes and a board-empty row exists, every row has at least two exterior sites. The same multi-site counts alone suffice at the numerical test $s=1$ since all nonunit rows of size at least three are then covered by stock. No witness is assumed in this case.

## Arithmetic and coverage

The comparison is
$$
 \text{secondary allowance}+\sum_d C_d(s)+
 \text{single-exterior ordinary allowance}+J_b+E\le L(N-s).
$$
[widths.py](widths.py) uses 3,676 terminal integer rectangles in $(n,s)$ covering the whole displayed table, including the new interior column. On a rectangle use largest $N,n$ for stock and allowances, smallest $s$ for the secondary count and $C_d$ (each newly admitted short length replaces at least one stock slot), largest $s$ for $G$, and smallest $N$ minus largest $s$ for $L$. Take the divisor maximum over the union of possible gap ranges. Clipping the upper trace length at $\lceil N_{\max}/2\rceil$ is valid. A singleton rectangle that fails raises an error.

Width one is checked separately through 819 so that this branch does not depend on the external interval-omitter proposition. At a given order a longer regular board can be shrunk to a shorter regular board, preserving an endpoint when needed. We use this only when the discarded sites need no regularity. The two-regular-parts comparison at a fixed width can be omitted once the one-sided result applies at that same width. [audit.py](audit.py) checks these implications for each order and column, the formula for $S$, and the local examples. For reproduction see [Endpoint.md](Endpoint.md#replay).
