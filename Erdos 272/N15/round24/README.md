# Erdős Problem #272 at n = 15, Round 24

Round 24 starts from the 117 masks left open in [Round 23](../round23/README.md). The split-and-resume frontier search produced two complete exact-mask trees, both accepted by the extended C++ verifier.

## Replay results

The extended ledger now covers **1,838 of 1,953** canonical configurations, leaving **115 open**. The unchanged original verifier still covers 1,628, leaving 325 open. Round 24 adds **2 recoloring certificates** with **2,897,884 replayed nodes**. Neither passes the unchanged original verifier.

| Seven-term progressions covered | Open before | Newly replayed | Open after |
|---:|---:|---:|---:|
| 4 | 52 | 0 | 52 |
| 5 | 51 | 0 | 51 |
| 6 | 14 | 2 | 12 |
| 7 | 0 | 0 | 0 |
| **Total** | **117** | **2** | **115** |

The remaining masks are 52 four-core, 51 five-core, and 12 six-core cases. [Accepted certificates](verified_new.json) · [Open masks](unresolved.json) · [Frontier attempt logs](frontier-logs/)

## New exact-mask trees

| Mask | Nodes |
|---:|---:|
| 95 | 1,431,149 |
| 159 | 1,466,735 |

The logs for masks 95 and 159 contain the frontier attempts used to assemble the accepted trees. A separate, incomplete frontier run for mask 63 is preserved as `frontier-logs/63.partial.jsonl`; its tree did not reach complete replay and is not an exclusion in this round. Certificate hashes and exact-mask headers were checked against the ledger rows.

This round adds no Lean declarations. The inherited mode-22 structural and anchor reductions still lack a complete end-to-end Lean soundness theorem, so these computational exclusions do **not** prove the unconditional upper bound $t(15)\le109$.

AI assisted with frontier search, archive replay orchestration, and this report. Incomplete, capped, or timed-out attempts are not counted as exclusions.
