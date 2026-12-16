# Audit replay

Baseline commit e5891d7d1a274d0b345bb6150ede88515503f6f4. The workspace already contained ongoing formalization changes. This audit uses a separate directory with the requested checked source fragments and signed PDF snapshots. No push or publication was performed. [Hashes and tool versions](CHECKS/provenance.stdout)

The exact original pasted TeX, addendum TeX, and supplied integration script were unavailable. Search included the exact filenames and title in the repository and tracked TeX history, the relevant Downloads/Desktop files and audit archives, and the unrelated signed-incidence source. The exact PDF inputs are preserved under [SNAPSHOTS](SNAPSHOTS/). The fresh extraction reads the rendered verbatim appendix on pp. 30–32, omits page furniture, and normalizes spaces and curly apostrophes. Its Python AST matches the earlier independent recovery. It is a recovery of the printed program, with no byte-for-byte comparison against the missing TeX.

From this directory with Python 3.11 and PyMuPDF:

~~~sh
python3 CHECKS/extract_appendix.py > CHECKS/existing_arithmetic.py
env -u PYTHONOPTIMIZE python3 CHECKS/existing_arithmetic.py > CHECKS/appendix.stdout 2> CHECKS/appendix.stderr
env -u PYTHONOPTIMIZE python3 ../Audit/IndependentChecks.py > CHECKS/inherited-independent.stdout 2> CHECKS/inherited-independent.stderr
env -u PYTHONOPTIMIZE python3 CHECKS/adversarial.py > CHECKS/adversarial.stdout 2> CHECKS/adversarial.stderr
python3 COUNTEREXAMPLES/scope_witnesses.py > CHECKS/counterexamples.stdout 2> CHECKS/counterexamples.stderr
python3 CHECKS/finite_test.py 1000 2 0 > CHECKS/finite-example.stdout 2> CHECKS/finite-example.stderr
python3 CHECKS/make_ledger.py > CHECKS/ledger.stdout 2> CHECKS/ledger.stderr
~~~

The appendix replay returned the displayed endpoint ratios \(0.07825940548640821\), \(0.07475368578078805\), \(0.04463443896684422\). The inherited independent count returned 4,306 capacity cases with equality only at \((2,2,5),(2,2,6)\). The 24 totient checks and the finite sieve comparisons passed. [Printed program log](CHECKS/appendix.stdout) · [Independent arithmetic log](CHECKS/inherited-independent.stdout)

New checks exhaust 34,340 subfamilies of scaled intervals in six small endpoint boxes; 62,608 rational coordinate grids; 11,520 fixed-pair hull tests; and all admissible nonempty cliques for ground sizes three and four. For each \(n=5,\ldots,9\) there were 60 seeded greedy maximal clique draws, with possible repeated outputs. One explicit noninterval-core family supplements them. Tests exercise actual rooted budgets, all three few-avoider regimes, sign reflection of the hitting witness, shared residue scales, two disjoint dyadic paths, original-avoider transfer, and fixed-center recurrence. Scope examples include pairwise intervals without common core and equal supported traces with different exterior supports. The filtering tests produced 28 starred retained subfamilies after cover deletion. These counts are diagnostics and make no inference for larger grounds. The obsolete 20,709-case checker is not a dependency. [Adversarial log](CHECKS/adversarial.stdout) · [Scope witnesses](COUNTEREXAMPLES/README.md)

The finite CLI requires a verified upper bound on cover size as input. The recorded call with input 1000, 2, 0 is a recurrence demonstration under a stated cover hypothesis and returned inconclusive. It supplies no verified cover for arbitrary families at that order.

## Lean replay

After building the dependencies with the [rooted-packing replay](../RootedPackingLean/README.md), run this from the Lake project root with the same temporary build directory:

~~~sh
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean Nonstarred/AddendumAudit/CHECKS/LeanAudit.lean' audit "$audit_tmp"
~~~

The local run used Lean 4.19.0 and the existing temporary compiled dependencies. Near-star, rooted-window packing and the conditional deficit wrapper report only \`propext\`, \`Classical.choice\`, and \`Quot.sound\`. This audit did not add Lean proofs of the new addendum theorems. [Axiom output](CHECKS/lean.stdout)

## Typesetting

Compiled the two-page proposed-edits preview with Tectonic 0.17.0. Terminal stdout and stderr and the engine log are preserved. The preview was visually inspected; the build log had no undefined or multiply defined references or box warnings. The preview is a separate document with no inherited cross-references to check. Exact merged-source diagnostics remain pending. [Build log](CHECKS/patch-build.log) · [Integration notes](INTEGRATION.md)
