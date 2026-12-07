# Order thirteen covered-core branch

This folder contains an independent finite-search prototype for the remaining empty-transversal-graph case at $n=13$. Work on that prototype is **paused** while the investigation targets lowering the analytic eventual-equality cutoff to 13. No order-thirteen theorem or complete finite certificate is claimed here.

## Reduction being checked

An order-thirteen counterexample has at least $80=\binom{13}{2}+2$ members. The existing independently replayed endpoint certificate excludes a distinct intersection of size at least nine. In the pair-free branch, the signed-incidence diagonal
$$
K'(S)=\binom{|S|-1}{2}-a_3(S)-a_4(S)-a_6(S)
$$
is nonnegative, and vanishes only on arithmetic progressions, for every set $S\subseteq[13]$ containing no seven-term progression. Then every pairwise intersection has size at most six and contributes zero to the off-diagonal form. The usual point, 3-AP, 4-AP and 6-AP incidence columns eliminate all row relations. An independent exhaustive check of this **diagonal arithmetic only** examined 7,891 sets with no 7-AP and found 175 zero cases, all progressions.

There are eight seven-term APs on $[13]$, in five reflection classes. Therefore the empty-graph branch must contain a member $A$ covering one of these five cores $T$. Every other member has an AP or empty trace on $T$, because its intersection with $A$ is an AP and intersections of two APs are APs or empty. Minimal-counterexample compression gives two branches: $T$ is a member, or $T$ is missed by a member. In the latter branch the search fixes a member $A\supseteq T$ and retains the required disjoint witness through the compression test for $T$.

## Search conditions

Each root fixes $T$ or a member $A\supseteq T$. It searches for 79 more members, with these necessary conditions from the minimal counterexample:

- no member has size below three, and all selected sets are pairwise compatible;
- every ground pair is missed by a selected member;
- every point has a short avoider of size at most eight and at least four distinct avoiders;
- AP subsets of the fixed member are either selected or missed;
- all distinct intersections have at most eight points;
- at either endpoint, the avoider quota is 14, raised to 21 when the covered 7-AP contains that endpoint.

The endpoint increment is $B(6)=7$ from the endpoint-anchor lemma. Reflected roots are identified only when reflection fixes the selected core. This leaves 280 roots.

`generate.cpp` creates a branch-and-bound proof stream. `replay.py` reconstructs the AP compatibility graph and all obligations independently, then feeds the proof stream to `proof_kernel.cpp`. The proof kernel checks the clique-color bounds, endpoint quotas, and distinct-avoider quota bounds. The initial root (the member $T=\{1,2,3,4,5,6,7\}$) did not finish in a 14-minute exploratory run. Its partial stream was removed. There is no certificate or new exact value yet.

## Reproduction

The separate [AP avoider screen](ap_avoider_screen.py) enumerates the $2^{12}$ possible subsets $B\subseteq[13]\setminus\{c\}$ for each center and counts rooted APs whose intersection with $B$ is an AP. It is exploratory data for a possible analytic lemma; it does not enumerate or certify admissible families.

From the project root:

~~~sh
g++-15 -O3 -std=c++17 N13N14/CoveredCore/generate.cpp -o /tmp/n13-core-generate
g++-15 -O3 -std=c++17 N13N14/CoveredCore/proof_kernel.cpp -o /tmp/n13-core-kernel
/tmp/n13-core-generate 13 core N13N14/CoveredCore/N13core
gzip -n N13N14/CoveredCore/N13core.proof
python3 N13N14/CoveredCore/replay.py N13N14/CoveredCore/N13core /tmp/n13-core-kernel --order 13 --mode core
~~~
