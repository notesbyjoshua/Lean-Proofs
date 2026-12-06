# Cheaper certificates for the n = 15 core cases

## Search comparisons

The branch-lookahead generator produced certificates for previously open masks **446** and **671**, both accepted by the unchanged mode-22 verifier. Its lookahead considers a few alternate mandatory witnesses and estimates the remaining colors and candidates in their children. The original ordering also closed `671` in the matched 175-second, 450,000-node run. The lookahead replay used 350,858 nodes versus 354,007 for the original, a 0.89% reduction. **334 masks remain on the original-verifier ledger**. [Remaining masks](unresolved.json) · [New exclusions](verified_new.json)

Saturation-based vertex ordering kept the original verifier and had the largest tree reductions on the two controls tested. Recoloring inside the search also reduced the tree sizes on two controls. That trial used an experimental verifier that reconstructs an alternate greedy coloring at a new leaf. The checker rejected a copy with an invalid recoloring mode. It accepted two previously open cases, `575` and `764`, which remain separate from the original-verifier ledger.

| Variant | Mask | Round 18 nodes | New replayed nodes | Reduction |
|---|---:|---:|---:|---:|
| Saturation ordering | 1087 | 157,811 | 119,609 | 24.2% |
| Saturation ordering | 319 | 331,647 | 274,836 | 17.1% |
| Recoloring leaf | 1087 | 157,811 | 138,879 | 12.0% |
| Recoloring leaf | 1150 | 221,102 | 173,745 | 21.4% |

The original-verifier claims retain the mathematical scope of mode 22. Wall times are recorded for reproducibility and varied with parallel load. [Full attempt data](benchmarks.json) · [Experimental recoloring trees](experimental-certificates/)

## Root screens

| Probe | Coverage | Result |
|---|---:|---|
| Ternary core contrasts | 93 four-core masks | Removed 25 candidates across seven roots. Closed zero roots. |
| Contrasts with alternate weighted colorings | 93 four-core masks | Removed 56 candidates across ten roots. Closed zero roots. |
| Three compatible witnesses for mandatory requirements | 27 masks | Removed ten candidates across seven roots. Closed zero roots. |
| Signature domination and neighborhood coloring | 20 masks | Removed zero candidates. |
| Fractional packing with resource and coloring cuts | 20 masks | Final numerical upper values ranged from 143.874 to 189.1193. The target is 110. |

The packing probe used centered resource classes, multiple global colorings, required witnesses and nonstarredness. On square four-core instances it also added spectral inequalities for individual columns and core contrasts. These numerical runs measure the strength of the relaxation, and the rounded rank witnesses below use exact integer replay. Zhanfu Yang's centered analysis motivates exploiting private resources, while color-class conflict reasoning provides a separate way to strengthen Boolean clique search. [Yang's AP intersection paper](https://arxiv.org/html/2607.23004v1) · [Li and Quan's MaxSAT clique paper](https://mlanthology.org/aaai/2010/li2010aaai-efficient/)

## Rank-deficit, packing, and rectangle tests

**Rank deficit and small minors.** Of the 334 open legacy masks, 93 have deficit budget zero, 142 have budget one, and 73 have budget two. The remaining 26 have larger budgets. Lean proves that a space of strictly deficient directions injects into the quotient by the span of the positive incidence rows. A certificate of (d+1) such directions contradicts a rank deficit of at most (d). The proof uses the signed Gram identity and completion of squares for a direction in the row span. The two- and three-direction checks use exact leading minors of a lower comparison quadratic. Positive and negative cross-moment bounds provide an entrywise envelope for that comparison. [Rank argument](../RankDeficit.lean) · [Moment bounds](../RankDeficitEnergy.lean) · [Minor tests](../RankDeficitMinors.lean)

**Private-point packing.** For a mask containing a seven-term core, an outside point is private when no AP inside the mask contains both the core and that point. Lean proves that a compatible member containing the core cannot share such a point. There are two non-AP exceptions to having a private point over the full universe, ((5461,24575)) and ((21844,32765)), written as core and member mask. Each member contains at least eight cores. Lean checks nonemptiness for up to seven cores and proves the transition checker for the 256-subset packing table sound. It also checked an actual 256-entry table from a sampled branch of mask `78`, with four covering rows and three private footprints. The covering-group bound was 29,492 scaled units, and the hybrid directional bound decreased from 1,123,947 to 1,110,839. [Private points and packing checker](../PrivatePacking.lean) · [Checked table](../PackingExample.lean)

**Rectangles.** Lean verifies that the four-pair contrast factors into the product of two opposite point differences. For the spectral bound a direction has to vanish on every eligible AP in the pool. Rectangles occurred much more often in restricted states than at the roots. [Rectangle support theorem](../RankDeficitEnergy.lean)

The pilot used 117 constructed contexts, including 12 roots, and 176 states sampled just before a branch of the current search. The rank tests closed 30 constructed contexts, all of which also passed a cheap size, coloring or column-signature check. On the 176 sampled branch states they found **three local cuts** after the original rules had reached a branch. Two use rectangles in mask `78`, and one uses a two-direction comparison in mask `181`. The 256-state packing bound tightened 66 individual directional bounds across both samples, with two additional positive directional gaps and no additional positive-definite closures in this sample.

The exact local replayer regenerates the eligible positive columns, the signed kernel weights, independent color classes, and the integer leading-minor tests. The local witnesses assume the completion stays in their supplied branch pools. They establish no new whole-mask exclusions. [Local witnesses](local-rank-witnesses.jsonl) · [Exact replay output](local-rank-replay.log) · [Lean axiom output](lean-axioms.log)

The measured priority is to use a small ordering portfolio with the unchanged verifier, and to apply rank tests and rectangles selectively after narrowing the pool. This pilot found no evidence for running the expensive LP screen at every root.

## Reproduce the probes

Run these commands from `Erdos 272/N15` with GCC 15 and Python with NumPy and SciPy. The source uses the archived generator for its original pool and requirement construction.

```sh
build_dir=$(mktemp -d)
mkdir "$build_dir/pools"
g++-15 -O3 -std=c++17 -Wno-return-type cheap-certificates/root_probe.cpp -o "$build_dir/root_probe"
four_masks=$(python3 -c 'import json; print(*[m for m in json.load(open("round18/unresolved.json")) if m.bit_count()==4])')
sample_masks=$(python3 -c 'import json; print(*json.load(open("cheap-certificates/sample.json")))')
triple_masks=$(python3 -c 'import json; print(*sorted(set(json.load(open("cheap-certificates/sample.json"))) | {m for m in json.load(open("round18/unresolved.json")) if m.bit_count()==7}))')
"$build_dir/root_probe" contrasts $four_masks
"$build_dir/root_probe" multiple $four_masks
"$build_dir/root_probe" triple $triple_masks
ROOT_DATA="$build_dir/pools" "$build_dir/root_probe" dump $sample_masks
OPENBLAS_NUM_THREADS=1 python3 cheap-certificates/probe_pool.py lp "$build_dir" cheap-certificates/sample.json
OPENBLAS_NUM_THREADS=1 python3 cheap-certificates/probe_pool.py dominance "$build_dir" cheap-certificates/sample.json
```

The branch experiments use [branch-lookahead.py](branch-lookahead.py), [saturation-order.py](saturation-order.py), and [recolor-leaf.py](recolor-leaf.py). Each takes the archived C++ source and emits the experimental source. The recoloring script takes `generator` or `verifier` as an additional first argument. Build the original verifier for the ordering experiments and the extended verifier for recoloring. Use the same generator capacities and compiler options as Round 18. To reproduce reverse-tie controls, apply the Round 18 vertex tie-order substitution to the generated lookahead source. The benchmark file records source variants, budgets, and node counts for the individual attempts. [Round 18 build commands](../round18/README.md#reproduce-or-replay) · [Benchmark data](benchmarks.json)

To replay the local rank witnesses with integer arithmetic, run `python3 cheap-certificates/replay-rank-witnesses.py cheap-certificates/local-rank-witnesses.jsonl --packing-example cheap-certificates/packing-example.json`. Build `rank_probe.cpp` with GCC 15 and C++20 to regenerate the constructed contexts. The recorded constructed sample uses masks `15 78 278 181 654 1101 243 442 1115 191 695 702`. For branch states, [sample-states.py](sample-states.py) inserts a sampler into the archived generator. Run it for individual masks with a node cap of 5,500 and set `SAMPLE_CONTEXTS` to a per-mask text file. Then use `rank_probe --states DIRECTORY 78 278 181 654 243 442 191 695 702`. Setting `RANK_PROBE_WITNESSES` to an output path records the rank witnesses surviving the cheap comparison screens.
