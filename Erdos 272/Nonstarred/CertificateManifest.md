# Certificate and replay manifest

All commands are run from the Erdős 272 Lake project. The arithmetic verifiers below cover the stated capacities and anchor positions. Their coverage is independent of the archived unrestricted-family search trees.

## Arithmetic checks

| Scope | Results | Measured time |
| --- | --- | --- |
| Finite near-star capacities | 4,306 triples, maximum zero at $(2,2,5)$ and $(2,2,6)$ | 0.001 s |
| C++ three-anchor count, $4\le n\le499$ | 24,371,424 explicit anchor positions, 3,078 witness unions, 1,806 conflict matchings. Rows passing the coarse bound were covered directly. Only $n=5$ remained unresolved by the final bound. | 3.034 s |
| Independent Python replay, $6\le n\le73$ | 1,150,611 anchor positions and 1,792 conflict matchings. Every anchor position passed. | 6.357 s |

The C++ checker reconstructs the old formula and gives the old last unresolved exact row 73. Its coarse test also uses the relation between the three anchor gaps, so its last unresolved coarse row is 157. The C++ checker independently verifies each matching it generates via disjoint endpoints and containment. The second implementation constructs all line progressions as integer masks and augments from a free witness towards an AP. It checks the entire range where the reconstructed old exact formula left any open rows and where the new bound needs finite improvement. The analytic bound covers $n\ge500$ and the elementary proof covers $3\le n\le5$.

| Source | SHA-256 |
| --- | --- |
| [verify_capacity.py](verify_capacity.py) | 062adff81bec92ca813e0109fbb871550660ac8b79666bb9b95a585c11d764d2 |
| [verify_three_anchors.cpp](verify_three_anchors.cpp) | 10d928007e5e0dbead1297040525f503a665b69ba5cf29af247f7fb54eab63fe |
| [verify_three_anchors_independent.py](verify_three_anchors_independent.py) | c06a5729bbcaf52f5aaab37e4860a7857921e2d91e70dfd38a8b4a151a4b8a6d |

~~~sh
python3 Nonstarred/verify_capacity.py
work=$(mktemp -d)
g++-15 -O3 -std=c++17 -Wall -Wextra Nonstarred/verify_three_anchors.cpp -o "$work/verify"
"$work/verify"
python3 Nonstarred/verify_three_anchors_independent.py
~~~

## Lean

~~~sh
work=$(mktemp -d)
mkdir -p "$work/Nonstarred"
lake env lean -o "$work/Nonstarred/TotientTail.olean" Nonstarred/TotientTail.lean
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean Nonstarred/SharperCapacity.lean' _ "$work"
lake env lean Nonstarred/SharperNearStar.lean
~~~

The theorems sharperCapacity_tail and sharperCapacity_finite cover $t\ge24$ or $M\ge55$, and $t\le23$ with $M\le54$, respectively. They use the same integer inequality, with natural lengths and $2\le l\le t$, $7t<3M$.

$$
 2J(l,M)+2(l+M)+t(t+1) \le 2\bigl(\Phi(l)+\Phi(M)\bigr).
$$

The finite proof checks, for each $M$, just the largest allowed $t=\min(23,\lfloor(3M-1)/7\rfloor)$, then uses monotonicity in $t$. Its five row batches run using kernel reduction. The analytic proof uses the real polynomial and the exact same rectangle and totient definitions as the finite proof.

The modified totient module verifies the rectangle sieve and quadratic totient bound with Lean axioms propext, Classical.choice, and Quot.sound. The new near-star module checks the parity arithmetic, the exact contrapositive witness size, the normalized extents, the cancellation, and the chain count in the full shadow. Its reported dependencies are subsets of the same three axioms. The geometric counting arguments and the use of Simonovits–Sós's extremal theorem are in the written proofs.

The clean capacity run exited successfully in 87.56 s wall time with 53.21 s user CPU time. Lean reported:

~~~text
'Erdos272.Nonstarred.sharperCapacity_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.Nonstarred.sharperCapacity_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.Nonstarred.sharperCapacity' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Comparison with the archived family searches

The established unrestricted $n=13,14$ workflow contains 825 certificate modules and 21,143,819 search nodes. A size-median core module for $n=13$, Case0754, contains 862 nodes and replayed in 145.14 s wall time including startup and I/O, with 5.98 s user CPU time. The size-median $n=14$ core module, Case0012, contains 5,003 nodes and replayed in 125.79 s wall time with 26.56 s user CPU time. Both samples ran while other Lean checks were active. The arithmetic anchor checks instead use fixed counting catalogues and polynomial-size bipartite matchings for each anchor placement. Their timings measure the three-anchor subclass and give neither a time estimate nor coverage for the remaining family search.

At one fixed centre the short-witness condition alone leaves 3,784 candidate subsets at $n=13$, 7,800 at $n=14$, and 530,396,341 at $n=30$. These counts are $\sum_{j=2}^{n-1-\lfloor(3n+2)/10\rfloor}\binom{n-1}{j}$. They precede all compatibility and compression filters.

The sample command was /usr/bin/time -p lake env lean -R N13N14 N13N14/ErdosReplay/Cases/CASE.lean with the corresponding case basename. The comparison uses the [archived verification record](../N13N14/FORMALIZATION_PROGRESS.md). No certificate modules or archived source were edited.

## Disjoint two-point transversals

The [four-pattern count](DisjointTransversals.md) bounds catalogue slots and subtracts conflicts with distinct endpoints. It uses exact integers. In the finite range $6\le n\le649$, the C++ run tested 599,748,201 partitions of four anchors into two transversal pairs, generated 4,440 filtered catalogues and checked 375 matchings. The last rows requiring explicit partitions, filtered catalogues and matchings were 122, 32 and 24, respectively. Every row passed in 7.10 s. The Python replay constructed the AP catalogue by enumerating progression masks and used the reverse orientation for augmenting paths. It checked all 711,990 partitions for $6\le n\le32$, with 4,440 filtered catalogues and 375 matchings, in 1.56 s. The universal bound uses the C++ checks together with the coarse bound and the analytic tail in the proof.

| Source | SHA-256 |
| --- | --- |
| [verify_disjoint_transversals.cpp](verify_disjoint_transversals.cpp) | `57380b45b026410d1e9f267df11f20afdbe932fc36d0356b426d398a88d0cdb0` |
| [verify_disjoint_transversals_independent.py](verify_disjoint_transversals_independent.py) | `48490d73bec47bd4abd5a3c772a419f9b3bf95edd8c39408b6e15d3e07e68e73` |

~~~sh
work=$(mktemp -d)
g++-15 -O3 -std=c++17 -Wall -Wextra Nonstarred/verify_disjoint_transversals.cpp -o "$work/verify"
"$work/verify"
python3 Nonstarred/verify_disjoint_transversals_independent.py
~~~

The [missing-degree estimate](DisjointTransversals.md#a-cutoff-for-stars-with-many-missing-edges) for the remaining star uses an embedded exact check for $9\le n<32$. It closes all 211,573 combinations of order, leaf AP, centre and missing degree in about 0.27 s, with largest excess $-6$. This supplements the analytic estimate at $n\ge32$.

## Long-intersection certificates

The analytic [five-term intersection bound](FiveTermIntersections.md) and [short-avoider bound](SharperNearStar.md) justify the search domain. At each order, any counterexample has two distinct members whose intersection is an AP of at least six points and has a short avoider of each point. Keep these two anchors and one such witness per point, and extend to precisely $\binom n2+2$ members. The target is at least $n+2$, so all the witnesses can be retained. The graph vertices are the subsets of size at least two, with adjacency exactly when the intersection is a nonempty AP. Every root fixes a compatible pair with intersection length at least six and asks for $\binom n2$ further pairwise compatible vertices from their common neighbourhood, subject to the outstanding short-avoider obligations. The root and search rules do not require compression or restrict the transversal graph. They therefore test a superset of the residual domain.

The generator classifies intersections by consecutive gaps. The replay enumerates every possible AP directly by its first point, positive step and last point. It reconstructs the entire compatibility graph and the root set independently. Each root record gives the two sets as masks, with bit zero for the first point, followed by the number of bytes in its proof. The compressed proof stream has six node types.

- `L` certifies that the selected sets exhaust the number of available choices while a point still needs a witness.
- `S` uses too few remaining candidates.
- `N` certifies that a required point has no eligible short avoider.
- `W` branches on the first selected short avoider of a required point in a fixed order, removing previously tried choices. This covers every solution because each must have such a first witness.
- `C` uses a proper colouring of the remaining graph with fewer colours than the required number of choices.
- `B` branches on the largest selected vertex in the prescribed colouring order. Any unvisited prefix has too few colours to accommodate the required clique.

The replay checks the nonadjacency of vertices within every colour class and consumes exactly the specified proof bytes at each independently generated root. The verifier uses assertions and should be run with Python optimizations disabled, as in the command below.

| $n$ | Anchor roots | Proof nodes | Raw proof bytes | Replay time |
| --- | ---: | ---: | ---: | ---: |
| 8 | 14 | 1,273 | 1,317 | 0.019 s |
| 9 | 66 | 23,901 | 24,334 | 0.451 s |
| 10 | 266 | 271,868 | 274,811 | 9.964 s |
| 11 | 1,113 | 3,004,314 | 3,021,104 | 243.189 s |

| Source or certificate | SHA-256 |
| --- | --- |
| [generate.py](FiniteAnchors/generate.py) | `091819c16b7707a2ec829a243980eb400ddd8a2ffbbcb40fcc06f236e629e553` |
| [replay.py](FiniteAnchors/replay.py) | `e811ff4a6dcb22e71184fbdf80b162f54e3b7dc14c41ae42085edc6f7b07a210` |
| [N8.proof.gz](FiniteAnchors/N8.proof.gz) | `ab228954357d3c7994bed96438ff59e5f4f2e303d2d9b9eccbbec8772145fe0f` |
| [N8.roots.json](FiniteAnchors/N8.roots.json) | `aa2387bf1d0943de6da5dccb5488a6f191342666ec614ca458c06c09a99ee02e` |
| [N9.proof.gz](FiniteAnchors/N9.proof.gz) | `14ba5305ac8575bfa8812155c4681ad4d6add76bc6720e299f34e29ae979ecad` |
| [N9.roots.json](FiniteAnchors/N9.roots.json) | `674a4dd3eea2c135e87a7e9470e37f8ec88066946e2ff7c67bc08f4b50d38a8b` |
| [N10.proof.gz](FiniteAnchors/N10.proof.gz) | `7a46959c0add35b365784ec4e08116c9dabd0e76ff6df60350c7c7304f9c6778` |
| [N10.roots.json](FiniteAnchors/N10.roots.json) | `f3526c767d868475ca70eb4261fcbac759039ba00080d4a5c0d1b6f4f147548d` |
| [N11.proof.gz](FiniteAnchors/N11.proof.gz) | `4f788a900f6ab72091af56ae9c395d18b3d2b90f9a484cbea459b0ea172a7f6f` |
| [N11.roots.json](FiniteAnchors/N11.roots.json) | `7eb13724378fd28af39c988a4e41515f341f81c4e22370f7514cc9b1c0acb888` |

~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 Nonstarred/FiniteAnchors/replay.py
~~~

The 3,301,356 replayed proof nodes across four orders are about 16% of the 21,143,819 nodes of the archived unrestricted $n=13,14$ search. The domains and individual node checks differ, so the count gives a workload measure for the completed orders only. The new certificates were replayed by Python.

## Lean transversal deductions

~~~sh
work=$(mktemp -d)
mkdir -p "$work/Nonstarred"
lake env lean -o "$work/Nonstarred/Basic.olean" Nonstarred/Basic.lean
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean Nonstarred/TransversalReduction.lean' _ "$work"
~~~

The module verifies the transversal-pair compression implication, the four-pattern restriction and uniqueness of an actual pair in that branch, and the graph statement that a nonempty pairwise intersecting triangle-free edge set is a star. It also checks the leaf membership equivalence, arithmetic for the two missing-degree bounds, and the slack implication in the five-term proof. The `#print axioms` output lists only subsets of `propext`, `Classical.choice` and `Quot.sound`. The complete five-term rank argument, the catalogue upper bounds and the finite family certificates remain outside Lean.

## Empty-graph certificates

The [endpoint-anchor replay record](EndpointAnchors/Replay.md) gives the independent certificates for minimum intersection 7 at $n=12$, 9 at $n=13$, and 10 at $n=14$, together with the AP intersection and compression Lean audit. The three certificates cover the empty transversal graph branch at the stated thresholds.

## Exact order twelve

The [induced-path and transversal-star replay record](InducedPaths/Replay.md) closes the other empty-graph cases and both star cases at $n=12$, giving $t_{\mathrm{ns}}(12)=67$. The three additional order-twelve certificates contain 11,197,982 proof nodes. Details of the elementary centre-selection proof and the explicit eventual threshold are in [CentreSelection.md](InducedPaths/CentreSelection.md).
