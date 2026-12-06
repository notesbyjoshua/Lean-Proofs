# Erdős Problem #272 at n = 15, Round 22

Round 22 starts from the 129 masks left open in [Round 21](../round21/README.md). It applies a split-and-resume frontier search to selected six-core masks. Each assembled exact-mask tree was replayed by the extended C++ verifier before it entered the archive.

## Replay results

The extended ledger now covers **1,833 of 1,953** canonical configurations, leaving **120 open**. The unchanged original verifier still covers 1,628, leaving 325 open. Round 22 adds **9 recoloring certificates** with **5,108,775 replayed nodes**. None passes the unchanged original verifier.

| Seven-term progressions covered | Open before | Newly replayed | Open after |
|---:|---:|---:|---:|
| 4 | 52 | 0 | 52 |
| 5 | 42 | 0 | 42 |
| 6 | 26 | 9 | 17 |
| 7 | 0 | 0 | 0 |
| **Total** | **129** | **9** | **120** |

The remaining masks are 52 four-core, 51 five-core, and 17 six-core cases. Newly replayed masks and node counts:

| Mask | Nodes |
|---:|---:|
| 126 | 713,937 |
| 444 | 661,172 |
| 543 | 419,313 |
| 655 | 618,000 |
| 679 | 431,268 |
| 691 | 449,450 |
| 697 | 454,181 |
| 1055 | 733,038 |
| 1148 | 628,416 |

[Accepted certificates](verified_new.json) · [Open masks](unresolved.json) · [Frontier attempt logs](frontier-logs/)

## Search and replay method

For each mask, the search split the pending branch into subfrontiers, resumed those subproblems independently, and assembled the complete tree. The verifier replayed the assembled tree against the exact mask and checked the recoloring leaves and branch structure. The per-mask frontier logs preserve the split/resume attempts; only complete trees accepted by replay appear in `verified_new.json`.

The certificate hashes and five-field headers were checked against their ledger rows. This round adds no Lean declarations. The inherited mode-22 structural and anchor reductions still lack a complete end-to-end Lean soundness theorem, so these computational exclusions do **not** prove the unconditional upper bound $t(15)\le109$.

AI assisted with frontier search, archive replay orchestration, and this report. Failed, capped, or timed-out frontier attempts remain in the attempt logs and are not counted as exclusions.
