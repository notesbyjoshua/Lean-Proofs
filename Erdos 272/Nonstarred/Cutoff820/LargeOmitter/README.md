# Independent large-omitter checks

This directory preserves the earlier attachment LARGE_OMITTER_820.md, check820.py and pitch820.cpp. For the later complete argument see the [all-orders audit](../AllOrders/AUDIT.md). The following calculations are separate from that argument.

## Lean results

* Cover and Dense prove a three-pair cover from an edge with no private endpoint. If the root belongs to every pair and triple and their total exceeds n−1, twice the sum of pairs and crooked omitters is at most 11n+2. The stronger normalized bound is 511/100000 times (n−1)² for the sum. An omitter of size at most 0.06n then suffices to prove the desired upper bound.
* Bridge checks the 11,010 exception allowance and 110,328 nonunit stock at order 820. Bounds proves that for every n at least 820, rooted crooked count is at most (n−1)s−s²/2+0.018n² for any omitter of size s. Nonunit genuine rows of size at least three contribute at most 0.167n².
* Residues excludes all rooted multiples of a pitch whose root residue is missed by a member. It subtracts a full stock term for each multiple too large to carry an omitter. Missing proves the basic missing-edge count and the algebraic wing minimum. Intervals proves the endpoint coding inequality for given disjoint sets of actual and assigned intervals.
* Collapse handles a row of size at most three at every order from 5,300 when the first empty level s satisfies 40s² ≤ 81n, even for simultaneous collapse. The more general budget uses (5670+8000 times the number of other sites in the short row) times s at most 427n.

These are kernel-checked partial results. The endpoint coding inequality does not itself construct the absent intervals. The sharp Jain bound is not a hypothesis of the above theorems.

## Separate conditional arithmetic

Run `CXX=g++-15 sh replay.sh` here. The generated data go into the project's .lake/gap-audit directory. Both data files are pinned by SHA-256. The endpoint check extended.py uses full sums down to shorter sizes and passes for sizes 37–573 with few short rows and 4–573 with many. At 37–45 it uses the one-deletion gap prices on the nearest s−1 core sites and up to three groups per orientation. For at least two deletions the consecutive-pair and sieve bounds give at least floor((s−2)²/2). This version still requires the cited intrinsic, ordinary coverage and capacity estimates.

In uniform.py divide lengths by N=n−1 and take e=1/819 as the upper bound on 1/N. The input s/N lies below 0.701 by the near-star reduction. At s/N ≤ 0.05 and 40s² ≥ 81n use the price 0.81n. On the next twelve subintervals through 0.056 use the lower endpoint to price at most n. Reducing the price in (10.3) is valid by convex combination with Y ≤ D3. The joint comparison through 0.15 and from 0.32 onward uses the uniform exception and stock estimates, converting sigma to (s−1)/n. The intervening range uses pitch comparisons and at most N actual triples. In the many-short branch the Lean small-omitter exclusion allows starting at 0.06.

At step three split on whether an actual progression misses the root residue. If so, all multiples of three are off that residue, and the tail of the rooted reciprocal-square allowance can be reduced by at least 1/(9(m+1)) where m is the last included multiple index. This follows by integrating from m+1. Otherwise the off-residue contribution at step three vanishes. For pitches through 287, increments.cpp tabulates changes of the prefix maxima. medium.cpp checks the medium coprime and crossing counts through 1599. discounts.py bounds the large range by rational sieve constants and checks the transition inequalities. The total is bounded by summing each increment divided by its first index. The result covers arbitrarily large boards under the remaining counting inputs.

The joint checks used 195 and 22 boxes. The pitch checks used 23 and 7 boxes with few short rows, and 3,403 and 926 with many. These counts are for this alternative calculation only. The new all-orders manuscript has its own replay.
