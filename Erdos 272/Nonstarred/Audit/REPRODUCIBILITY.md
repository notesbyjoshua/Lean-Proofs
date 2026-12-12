# Reproducibility

- Workspace baseline HEAD was ffbfbb4b67d934671d5ccecf81ada2680f1c769f with clean git status.
- Platform Darwin arm64, Python 3.11.4, Apple clang 17.0.0 (clang-1700.0.13.5), Lean 4.19.0 (6caaee842e94), Lake 5.0.0-6caaee8.
- PDF SHA-256 ece6bb2c8e11c546758b6f995f27d6fea86a2a95a49999b83beb55da5c101cb1.
- Checklist SHA-256 5e8556e1b5ea777ded6eb45b698e87f2da86ab958def20c4c6f4588ad8a9d710.
- Lake manifest SHA-256 f4cb01d8079b4843bebcba8babba4b57c202c717375f002eab144008fdd54c5d. Lean toolchain SHA-256 55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea.
- The exact manuscript TeX and external arithmetic checker were not found by filename in the repository, Downloads or Desktop. Search also inspected the relevant audit and mathematics-log ZIP listings. No byte comparison against an external checker and no original TeX compile were possible. The original PDF has 32 pages. pdftotext was unavailable (shell command not found); PyPDF layout extraction succeeded.
- AppendixExtract.py reconstructs the verbatim printed Python on pp. 30–32, excluding page furniture, normalizing PDF-inserted space runs, converting PDF curly apostrophes to ASCII, and normalizing indentation. SHA-256 0448e91f006e1137d433dfcec4a5694b83d6f2c5d19e79883a167ef8a5bf9d6b.
- IndependentChecks.py recomputes finite capacity using direct gcd enumeration, checks the sieve constants by enumerating even subsets of the prime list, checks the explicit rank relation, and checks 1,024 small rooted interval collections. SHA-256 74fc964aa381b8e1bd9442e6dbe24d532d707841805589329765ff4cda5944b0. These are finite arithmetic and targeted checks. None enumerates admissible families.

From this directory:

    env -u PYTHONOPTIMIZE /usr/bin/time -p python3 AppendixExtract.py
    env -u PYTHONOPTIMIZE /usr/bin/time -p python3 IndependentChecks.py

Both exited 0. Appendix replay real time 0.04 seconds. Independent checks real time 0.24 seconds.

    All exact arithmetic checks passed.
    Endpoint bounds: 0.07825940548640821 0.07475368578078805 0.04463443896684422

    Capacity: 4306 cases, maximum 0, equality at (2,2,5) and (2,2,6)
    Prime sieve: all three rational comparisons pass
    Example 15.2: 36 AP intersections, 30 shadow pairs, exact row dependence
    Rooted intervals: 1024 subcollections, 1 positive lines

The appendix assertions bound M by 712 and R by 9471. The final ratio is less than .04464 and the contradiction threshold exceeds .04499. Displayed decimals are diagnostics; all decisions used rational arithmetic. The power comparisons raise positive rational endpoints to the third or seventh powers. Integrating the positive geometric series for the log yields the stated upper tail. Uniform extension is analytic and documented in the audit.

## Local Lean commands

Run from the Lake project. The first source-only pass compiled Basic, PrivateTriple, Counting, TotientTail and SharperNearStar. SharperCapacity and TransversalReduction initially could not find the Nonstarred import prefix because the project does not build these modules by default. A temporary module path resolved both failures. The following rerun exited 0 and only emitted standard axioms listed in LEAN_OBLIGATIONS.md.

    audit_tmp=$(mktemp -d)
    mkdir "$audit_tmp/Nonstarred"
    lake env bash -c '
    set -euo pipefail
    export LEAN_PATH="$1:$LEAN_PATH"
    for module in Basic TotientTail PrivateTriple TransversalReduction; do
      lean -o "$1/Nonstarred/$module.olean" "Nonstarred/$module.lean"
    done
    for module in Counting SharperCapacity SharperNearStar EndpointAnchors/EndpointBounds InducedPaths/Gap; do
      lean "Nonstarred/$module.lean"
    done
    ' audit "$audit_tmp"

Counting was checked in the initial pass. No remote workflows or exhaustive family runs were used. No previous finite certificates were required by the written headline theorems.

Final checks: the 57-claim ledger passed duplicate-label, dependency-closure, and acyclicity checks. The proposed TeX insertions were inspected as source. pdflatex was unavailable, so no compile or rendered verification was performed. The tracked diff passed git diff --check.
