# Erdős Problem #272 at n = 15, Round 21

Round 21 began from the 138 open reflection-canonical masks in [Round 20](../round20/README.md). Each accepted exact-mask tree was replayed by the extended C++ verifier before being recorded.

## Replay results

The extended replay ledger now covers **1,824 of 1,953** canonical configurations, leaving **129 open**. The original verifier still covers 1,628, leaving 325 open. Round 21 added **9 rank certificates** with 1,967,909 replayed nodes. None passed the unchanged original verifier.

| Seven-term progressions covered | Open before | Newly replayed | Open after |
|---:|---:|---:|---:|
| 4 | 52 | 0 | 52 |
| 5 | 51 | 9 | 42 |
| 6 | 26 | 0 | 26 |
| 7 | 0 | 0 | 0 |
| **Total** | **138** | **9** | **129** |

The remaining masks are 52 four-core, 42 five-core, and 26 six-core cases. [Accepted certificates](verified_new.json) · [Open masks](unresolved.json) · [Attempt log](attempts.jsonl) · [Replay checks](checks.log)

## Search passes

| Pass | Attempted | Accepted | Other outcomes |
|---|---:|---:|---|
| Early-color rank search on previously untried five/six-core masks | 41 | 3 | 38 timed out |
| Higher-budget retry of 20 five/six-core timeouts | 20 | 6 | 14 timed out |
| Overlap-forest pilot on four-core masks | 16 | 0 | 16 timed out; stopped early |
| Longer rank search on six-core masks | 26 | 0 | 3 hit the node cap; 23 timed out |
| 120-second rank retry on five-core masks | 16 | 0 | 16 timed out |

The nine accepted masks were `302`, `87`, `314`, `244`, `93`, `220`, `151`, `171`, and `662`. The longer searches recovered six masks from the five/six-core timeout set; the six-core search and the higher-budget five-core tail produced no certificates.

## Proof status

The rank leaves were checked against their exact branch states by the extended verifier. The Lean rank-deficit lemmas and residual bounds are documented in [Round 19](../round19/README.md). This round adds no Lean declarations. The complete mathematical soundness proof for the inherited mode-22 structural and anchor reductions remains open, so these computational exclusions do not establish the unconditional upper bound $t(15)\le109$.

AI assisted with search execution, certificate verification, and this report. Timeout and node-cap outcomes remain separate from accepted certificates in the attempt log.
