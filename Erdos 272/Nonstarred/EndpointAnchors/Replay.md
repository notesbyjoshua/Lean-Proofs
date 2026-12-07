# Endpoint and long-intersection certificates

These certificates exclude compressed counterexamples of size $\binom n2+2$ in the empty two-point transversal graph branch at the orders and intersection thresholds below. The bounds apply when at least one distinct pair has an intersection meeting the threshold.

| $n$ | Minimum intersection | Roots | Proof nodes | Uncompressed bytes | Generation | Independent replay |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 7 | 992 | 14,820,935 | 16,570,533 | 227.42 s | 230.78 s |
| 13 | 9 | 266 | 198,050 | 238,614 | 6.65 s | 6.06 s |
| 14 | 10 | 266 | 386,981 | 486,649 | 33.60 s | 25.82 s |

The replay times include Python graph and root construction, decompression, and C++ proof verification. A pure Python replay of the full $n=13$ and $n=14$ certificate files also passed, in 75.96 s and 308.35 s in the repeated run. The smaller $n=12$ threshold-eight test passed both replay paths on all 266 roots with 85,277 nodes. The threshold-seven certificate subsumes it.

## Coverage

For every size threshold in the table, the checker anchors every distinct compatible pair $A,B$ with an intersection of at least that size. It requires a clique of $\binom n2$ further members in their common neighbourhood. The candidates are the subsets of size at least three, since an empty transversal graph excludes actual pairs and nonstarredness excludes singletons. Each root checks these necessary conditions.

- Each centre has a member of size at most $n-1-\lfloor(3n+2)/10\rfloor$ missing it.
- Every pair of points is missed by a member.
- Each AP of length at least three contained in either anchor is selected or is missed by a selected member. This is the [AP compression lemma](Proof.md#compression-and-a-limitation-of-endpoint-data).
- Each ground endpoint has at least $n+1$ avoiders, increased by the largest applicable [one-sided AP correction](Proof.md#an-endpoint-bound-from-a-long-progression) from $A$, $B$, or their common progression. An anchor only supplies this correction directly when it is an AP. The two fixed members count towards the quotas and the witness obligations.

The generator recognizes APs by gap equality and enumerates anchor pairs. The replay enumerates APs by start, step and end, computes adjacency by exact AP traces, and reconstructs the anchors by assigning every point outside a proposed intersection to the first member, the second member, or neither. The roots file records the two masks and proof length per root. Root order, sizes, all proof bytes, and all node inferences are checked independently. An optional `--endpoint` restriction is available when generating or checking a separate certificate. The archived certificates above use all positions.

The proof tags `S`, `L`, `N`, and `E` witness respectively too few candidates, an unmet condition at the target size, absence of a required witness, and failure of an endpoint quota. `W` branches on the first selected witness for a particular condition and deletes each previously tried witness before the next branch. `C` and `Q` certify an insufficient number of colours for the remaining clique and for the remaining endpoint avoiders, respectively. `B` branches on the last selected vertex in the colouring order, skipping only prefixes with too few colours. A proper colour class can supply at most one clique vertex, including in the count restricted to avoiders. Every recursive branch uses only neighbours of the selected vertex. The C++ kernel consumes the graph and root conditions independently constructed by Python and checks the same proof language as the pure Python replay.

## Commands

Run from the Erdős 272 Lake project. Compile with assertions enabled and run Python without `-O`.

~~~sh
work=$(mktemp -d)
g++-15 -std=c++17 -O3 -Wall -Wextra Nonstarred/EndpointAnchors/proof_kernel.cpp -o "$work/kernel"
python3 Nonstarred/EndpointAnchors/replay.py 12 7 Nonstarred/EndpointAnchors/N12I7 --kernel "$work/kernel"
python3 Nonstarred/EndpointAnchors/replay.py 13 9 Nonstarred/EndpointAnchors/N13I9 --kernel "$work/kernel"
python3 Nonstarred/EndpointAnchors/replay.py 14 10 Nonstarred/EndpointAnchors/N14I10 --kernel "$work/kernel"
~~~

To regenerate a proof, compile `generate.cpp` with the same flags, then call the executable with the order, minimum intersection, and a temporary output prefix. Compress the emitted `.proof` file with `gzip -n` and pass the prefix to the replay command.

| File | SHA-256 |
| --- | --- |
| [generate.cpp](generate.cpp) | `099199c05b2e890617abad9c38f359e48de4f59c68e349841f65f9b3f72e384a` |
| [replay.py](replay.py) | `df7f7b9c44e4d6c1e12a6cff953b39d5ae540c678563bf21d2116c39f3d77397` |
| [proof_kernel.cpp](proof_kernel.cpp) | `a20eaccd1be5ae902b9029a404503ae52cca4f2602edefea13f4e177a020ff24` |
| [N12I7.roots](N12I7.roots) | `87927dba952df3f270deeac653c7a6fad1a4efeb9242ec9661f9092f18ba024e` |
| [N12I7.proof.gz](N12I7.proof.gz) | `1fb59c7167199e4829485997b91012133cf814783b7f315974c9289b11ca1b8c` |
| [N13I9.roots](N13I9.roots) | `7587ea3927eff4ab6f4ee1e7a5079efa351728532a2f602c9b88e3acbaf65e5d` |
| [N13I9.proof.gz](N13I9.proof.gz) | `c3e0cecd46e65823b677eb6773b0f63a3931197bb99c7e6dc63cd59dadd28226` |
| [N14I10.roots](N14I10.roots) | `a8b9c4fa5799ea15ef9ec3c72a31308a8eee8d0f9b65bad3c46abb48767cf83c` |
| [N14I10.proof.gz](N14I10.proof.gz) | `3ed683d17b980449eb39f9a9e739b645a30a9307b5535268d90143095bbc8de1` |

## Cost and remaining range

The three certified ranges have 15,405,966 nodes altogether, compared with 21,143,819 in the archived unrestricted $n=13,14$ verification. The domains and node costs differ. An exploratory threshold-six run at $n=12$ emitted 29,134,328 nodes before interruption, with no complete exclusion. That run rooted every compatible pair of intersection size at least six. A subsequent targeted search can restrict an $n=12$ empty-graph counterexample to maximum intersection six and require a member incident to at least two long edges, by the [matching theorem](Proof.md#long-intersections-forming-a-matching). There is no numerical bound yet on the full range of orders requiring such a search.

## Lean

~~~sh
work=$(mktemp -d)
mkdir -p "$work/Nonstarred"
lake env lean -o "$work/Nonstarred/Basic.olean" Nonstarred/Basic.lean
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -o "$1/Nonstarred/TransversalReduction.olean" Nonstarred/TransversalReduction.lean && lean Nonstarred/EndpointAnchors/EndpointBounds.lean' _ "$work"
~~~

The Lean module proves nonempty AP intersection, the AP compression obligation, the totient defect sum and its monotonicity, the numerical implication for one-sided line slack, and the adjacent-centre slack inequality. The axiom audit reports only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The endpoint counting argument and matching theorem remain written proofs. The finite clique certificates are replayed outside Lean.
