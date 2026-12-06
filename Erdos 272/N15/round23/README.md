# Erdős Problem #272 at n = 15, Round 23

Round 23 starts from the 120 masks left open in [Round 22](../round22/README.md). It applies the split-and-resume frontier method to three more six-core masks. Each assembled exact-mask tree passed replay by the extended C++ verifier.

## Replay results

The extended ledger now covers **1,836 of 1,953** canonical configurations, leaving **117 open**. The unchanged original verifier still covers 1,628, leaving 325 open. Round 23 adds **3 recoloring certificates** with **1,616,453 replayed nodes**. None passes the unchanged original verifier.

| Seven-term progressions covered | Open before | Newly replayed | Open after |
|---:|---:|---:|---:|
| 4 | 52 | 0 | 52 |
| 5 | 51 | 0 | 51 |
| 6 | 17 | 3 | 14 |
| 7 | 0 | 0 | 0 |
| **Total** | **120** | **3** | **117** |

The remaining masks are 52 four-core, 51 five-core, and 14 six-core cases. [Accepted certificates](verified_new.json) · [Open masks](unresolved.json) · [Frontier attempt logs](frontier-logs/)

## New exact-mask trees

| Mask | Nodes |
|---:|---:|
| 760 | 463,531 |
| 1103 | 403,559 |
| 1118 | 749,363 |

The per-mask logs preserve frontier splitting and resume attempts. Certificate hashes and exact-mask headers were checked against the ledger rows. The round adds no Lean declarations. The inherited mode-22 structural and anchor reductions still lack a complete end-to-end Lean soundness theorem, so these computational exclusions do **not** prove the unconditional upper bound $t(15)\le109$.

AI assisted with frontier search, archive replay orchestration, and this report. Failed, capped, or timed-out attempts are recorded separately and are not counted as exclusions.
