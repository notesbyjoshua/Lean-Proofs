# Proof dependencies

| Chain | Required inputs | Audit outcome |
| --- | --- | --- |
| Local few-avoider shadow bound | Primitive supply, privacy and rooted budget; omission paths and exterior pairs | Written PASS, no size cutoff or near-star premise |
| Local interval-core and all-noninterval shadow bounds | Same primitive and rooted results; interval core, outlier privacy and negative good pairs | Written PASS under the exact core and avoider hypotheses |
| Short-intersection stability | Fixed-pair normalization and hulls, private triples, elementary divisor bound | Written PASS, permits starred families |
| Transfer to the full family | Private-witness **selection** at every original avoider; short/long rooted AP count | Written PASS with ambient admissibility made explicit |
| Long-intersection matching, anchor and finite test | Stability or its finite recurrence, transfer, near-star | Conditional deductions, covering cardinality counterexamples only |
| Baseline exactness for $n\ge2^{112}$ | Lower construction, effective center, six mixed classes, deficit lemma, near-star | Separate written proof with the expanded bookkeeping; not a premise of the addendum |
| Refined candidate at $1{,}220{,}000$ | Weighted/core and short-family counts, exceptions, rounded bootstrap, refined mixed budget, sieve and normalized deficit, near-star | Remains conditional in this audit. Some of the estimates and the final rooted packing are checked in Lean |
| Restricted pair-shadow and augmented ranks | AP feature defects, signed Gram identity, five-AP cancellation | Written PASS under the restrictions; unrestricted augmented rank fails |
| Universal nonstarred and pair-shadow conjectures | A new argument covering the remaining families | Open in the audited manuscripts |

The exact local shadow and short-intersection stability chains are independent of each other. The full original effective tail and the concurrent threshold literature are outside the addendum's dependency graph.

## Remaining work in order

1. Obtain the matching original and addendum TeX sources, preserve them verbatim, and run the integrated source and reference build. The available rendering and older unrelated TeX file cannot establish this step.
2. Close the full refined mixed-family budget and its integration into the center/exceptions proof if promoting the $1{,}220{,}000$ candidate. Keep the candidate declaration explicit until then. For Lean, the remaining theorem inputs are the center selection, the exceptional-witness count, and the full avoider budget.
3. Keep the dense long-intersection branch open. The matching reduction and the finite sufficient test only rule out a separately bounded cover. They do not resolve the cardinality or pair-shadow conjecture.
4. If pursuing novelty or publication, compare the exact hypotheses with overlapping current fixed-pair and short-intersection results and obtain independent human verification.

The [ledger](LEMMA_LEDGER.tsv) gives PDF locations and evidence. The [report](AUDIT_REPORT.md) contains the mathematical checks.
