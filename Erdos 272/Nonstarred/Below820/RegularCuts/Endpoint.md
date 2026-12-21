# An endpoint can be deleted only at a cost

**Theorem.** Let $n\ge13$. Suppose distinct members of a family of nonempty subsets of $[n]$ intersect in nonempty APs, and the family has empty total intersection. If removing a fixed endpoint from every row leaves only APs or empty traces, then
$$ |F|\le 1+\binom n2. $$
In particular this holds when an interval of length $n-1$ is contained in one member. The endpoint need not be the same in different families. The hypothesis concerns all rows for one fixed choice of endpoint.

This written proof uses a small-order calculation. The [regular interval estimates](RegularIntervals.md) cover $n\ge47$, including the established theorem above 819. Here is a second argument for the lower end. Its counting lemma works for any size.

## Two catalogues on the same line

Reflect and translate to put the exceptional site at 0 and write $N=n-1$. A singleton would force a common point. Denote by $H$ the rows avoiding zero. These are APs on $[N]$ with at least two sites. Denote by $T$ the traces on $[N]$ of rows containing zero. They are nonempty APs, including possible singletons. Each catalogue is a set. An AP in both catalogues represents two different rows. Each $H$ must meet every other $H$ and every $T$. The intersection of two distinct traces in $T$, after adjoining zero, must be an AP starting at zero.

Fix a step $d$ and residue line $L$ of step $d$ in $[N]$. In the following discussion only traces of **exact** step $d$ and at least two sites are considered. Call consecutive pairs on the line edges. Assign each $T$-trace from this group the entire edge interval between its endpoints, except that a prefix $d,2d,\dots,jd$ is assigned only its last edge.

**Packing lemma.** The assigned edge intervals are disjoint. If the traces share an edge, the rooted intersection contains zero and that pair, with no intermediate site of either trace. Its step is therefore $d$. This forces both traces to contain $d$ and to be prefixes. Distinct prefixes have distinct final edges. The need to shorten the assignment on prefixes is real.

Use these rules with any *candidate* lists containing the actual catalogues. Let $p_L$ be the largest number of disjoint assigned intervals among the $T$ candidates on $L$. Compute it by repeatedly taking the earliest finishing interval compatible with the previous choices. This is optimal by replacing the first interval of an optimum by that earliest finisher, leaving room for the rest. Sharing an endpoint site is allowed. Let $h_L$ be the largest number of $H$ candidates on $L$ covering one site. Pairwise intersection on a line implies a common site, by taking the greatest left endpoint.

**Joint bound.** At pitch $d$ the total count in the two catalogues is at most
$$
 U_d=\max\left\{\sum_L p_L,\ \max_L(h_L+p_L)\right\}.                 \tag{1}
$$
If there is no actual $H$ at this step, use the first entry. Otherwise all actual $H$ of this step lie on one residue line and **every** actual $T$ of this step lies on the same line, since it must intersect this omitter. Thus one cannot use the full primary packing and independently add the stock of omitting APs. This adapts the exclusion of incompatible residues in [Jain, §5, source lines 304–324](https://github.com/samyakj5/erdos-272/blob/3ec1f327f5d213daad737881db9a4abe540c8909/paper/tex/pairs.tex#L304-L324) to the AP traces of possibly crooked rooted rows. No numerical result of that paper is assumed.

Add the number of singleton $T$ candidates to $\sum_d U_d$ and call the result $U(H,T)$ for candidate catalogues $H,T$. This is an upper bound on the size of every represented family and is monotone under adding candidates. In particular the candidate lists themselves need not be mutually compatible.

## Shortest witness and elimination

Suppose a violation exists. Let $B$ be the first actual omitter in order of increasing cardinality, breaking ties by increasing $\sum_{i\in B}2^i$. If its size exceeds $\lceil N/2\rceil$, every omitter is an interval. In this special case one may use the following direct count. The rooted rows with at least two board sites take one edge each by the packing lemma. Each omitting interval strictly internal to the board takes its immediate exterior pair. These pairs are distinct and none can be a rooted edge, since the trace would miss the interval. If the intersection of the omitting intervals is $[u,v]$, the remaining boundary intervals number at most $N-v+u$ and the singleton traces at most $v-u+1$. This proves the target. The argument also covers any size if all omitters are intervals.

Otherwise take all APs no earlier than $B$ intersecting $B$ as possible $H$ and all nonempty APs intersecting $B$ as possible $T$. Repeat the following rules.

1. Stop this witness if $U(H,T)\le 1+\binom n2$. Also stop if some site of $B$ has at most three remaining candidates missing it across both lists. This uses [few_avoider_bound](../../NearStarLean/GlobalCatalogue.lean#L328), whose only hypotheses are admissibility, a ground site and at most three rows omitting it.
2. Test an omitter candidate $A$ by restricting both lists to traces meeting $A$. If the resulting bound is at most the target, remove $A$ from $H$. Removal of $B$ ends the case.
3. When no omitter is removed, test each rooted candidate $A$ by restricting $H$ to traces meeting $A$, and $T$ to $A$ itself and traces $C$ for which $\{0\}\cup(A\cap C)$ is an AP. Remove $A$ from $T$ if that bound is at most the target. Return to the first rule after any removal.

A violating family with this witness survives every deletion by induction. Each hypothetical test uses a superset of all rows compatible with the tested row. Temporary restrictions are used only for the bound on that row. The procedure never chooses a branch on whether to include a row. If no deletion or stopping rule applies, the checker returns failure.

## Replay

[endpoint.cpp](endpoint.cpp) uses integer arithmetic, one bit per board site and a separate catalogue for each type. The domain is $12\le N\le45$, $2\le |B|\le\lceil N/2\rceil$, with every feasible start and positive step. Increasing the right endpoint at each start generates every nonsingleton AP exactly once. The largest bit index is 45. For each ending site the packing scan needs only the largest candidate start, since later starts make compatibility easier. It tests the upper bound again after every four omitter deletions using all still untested candidates.

The replay passed all **45,075 shortest witnesses**. Of these 37,399 closed immediately and 20 used the few-omitter check. It made 384,146 bound evaluations, removing 210,162 omitter candidates and 2,722 rooted candidates across the separate tests. These counts concern individual APs, with no enumeration of families. The order range is restricted only for the replay. Nothing here infers the nonstarred result from the unrestricted maxima at 13 or 14.

Run from this directory with a C++17 compiler, for example

```sh
work=$(mktemp -d)
g++-15 -std=c++17 -O3 -Wall -fsanitize=undefined -fsanitize-undefined-trap-on-error endpoint.cpp -o "$work/endpoint"
"$work/endpoint"
python3 -B widths.py
python3 -B audit.py
```
