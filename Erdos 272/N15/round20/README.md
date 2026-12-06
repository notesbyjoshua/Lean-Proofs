# Erdős Problem #272 at n = 15, Round 20

Round 20 began with the 194 reflection-canonical masks left open in [Round 19](../round19/README.md). Each accepted tree below was replayed by the extended C++ verifier for its exact mask before it entered the checkpoint.

## Replay results

The extended ledger now covers **1,815 of 1,953** canonical configurations, leaving **138 open**. The original verifier still covers 1,628, leaving 325 open. Round 20 added **56** accepted certificates with 5,030,994 total replayed nodes. The new trees used 55 rank leaves and one recoloring leaf; none passed the unchanged original verifier.

| Seven-term progressions covered | Open before | Newly replayed | Open after |
|---:|---:|---:|---:|
| 4 | 63 | 11 | 52 |
| 5 | 95 | 35 | 60 |
| 6 | 36 | 10 | 26 |
| 7 | 0 | 0 | 0 |
| **Total** | **194** | **56** | **138** |

The 138 open masks consist of 52 four-core, 60 five-core, and 26 six-core cases. [New accepted certificates](verified_new.json) · [Open masks](unresolved.json) · [Attempt log](attempts.jsonl) · [Replay checks](checks.log)

## Search passes

| Pass | Masks attempted | Accepted | Other outcomes |
|---|---:|---:|---|
| Early-color rank search on five- and six-core masks | 90 | 41 | 49 timed out |
| Alternate candidate-order retry | 16 | 0 | 16 timed out |
| Higher-budget retry of timed-out five- and six-core masks | 20 | 4 | 6 hit the node cap; 10 timed out |
| Early-color rank search on four-core masks | 50 | 11 | 39 timed out |
| Higher-budget retry on the 13 untried four-core masks | 13 | 0 | 13 timed out |

The alternate-order pass was stopped after its selected 16 cases produced no accepted tree. In the longer five- and six-core retry, masks `2575`, `2695`, `2063`, and `1051` produced independently replayed trees. The longer retry on the 13 higher-pool four-core masks did not produce a certificate.

## Soundness and proof status

The rank leaf checks sparse signed directions against the current branch and computes exact integer bounds; its mathematical rank-deficit and residual inequalities are in [RankCertificate.lean](../RankCertificate.lean). The recoloring leaf reconstructs its color cover and checks the claimed deficit. These checks establish acceptance relative to the extended replay format. The inherited mode-22 structural and anchor reductions still lack a complete end-to-end Lean soundness theorem, so this checkpoint does **not** prove the unconditional upper bound $t(15)\le109$.

Round 20 adds no Lean declarations. Its certificates were independently replayed locally; the reusable rank, coloring, quota, packing, and core-index Lean modules and their compilation records remain in [Round 19](../round19/README.md). The n = 13, 14 exact-value theorems and their set-theoretic audit are separate and unchanged by these n = 15 searches.

AI assisted with search implementation, certificate replay orchestration, and this report. The attempt ledger records timeouts and node-cap outcomes separately from accepted certificates.
