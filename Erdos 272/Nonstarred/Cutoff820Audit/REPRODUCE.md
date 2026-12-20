# Reproduction record

Run from this directory with assertions enabled. Local arithmetic used Python 3.11.4 and Homebrew GCC 15.2.0. The proof environment is Lean and Mathlib v4.19.0, pinned by the Lake project. The historical base was dc69e4864eed82f5f5a7d3b600183468b21a73e3. The old CI receipt is from ab5478946784650d466734c090f6318dffc2f107.

## Separate all-orders archive

See [the all-orders replay](../Cutoff820/AllOrders/REPLAY.md) for both compiler runs, hashes and Lean module checks. The commands below concern the older archive.

## Arithmetic runs

| Exact local command, with `/usr/bin/time -p` and `PYTHONOPTIMIZE` unset | Exit | Elapsed seconds | Receipt |
| --- | ---: | ---: | --- |
| `python3 verify_820.py --jobs 4` | 0 | 84.85 | [original-820.log](replay/original-820.log) |
| `python3 dependencies/erdos272_concentrated_300_check.py` | 0 | 4.35 | [concentrated.log](replay/concentrated.log) |
| `python3 dependencies/short_core_check.py` | 0 | 4.85 | [short-core.log](replay/short-core.log) |
| `/tmp/e272-two-point` | 0 | 38.18 | [original-two-point.log](replay/original-two-point.log) |
| `/tmp/e272-two-checked` | 0 | 154.69 | [checked-two-point.log](replay/checked-two-point.log) |
| `python3 replay_contact.py --jobs 4` | 0 | 190.65 | [repaired-contact.log](replay/repaired-contact.log) |
| `python3 independent_coverage.py --jobs 4` | 0 | 176.63 | [independent-original.log](replay/independent-original.log) |
| `python3 independent_coverage.py --jobs 4 --repair` | 0 | 440.91 | [independent-repaired.log](replay/independent-repaired.log) |
| `python3 check_mutations.py` | 0 | 13.08 | [mutations.log](replay/mutations.log) |

The system `g++` points to Apple Clang and fails on the archived GNU aggregate header. Using GNU GCC 15.2, both the unmodified and checked builds pass. This GCC installation also lacked the UBSan runtime library. The local checked build used signed overflow traps and the standard-library bounds assertions.

~~~sh
/opt/homebrew/bin/g++-15 -O3 -std=c++17 -Wall -Wextra \
  dependencies/two_point_check.cpp -o /tmp/e272-two-point
/opt/homebrew/bin/g++-15 -O3 -std=c++17 -Wall -Wextra -ftrapv -D_GLIBCXX_ASSERTIONS \
  dependencies/two_point_check.cpp -o /tmp/e272-two-checked
~~~

To reproduce the failure of the original board group after enlarging the contact budget, call `group(820, 824, subdivide=False)` from `replay_contact`. The first failed pair is \((r,s)=(17,17)\) at \(p=147426\). The exploratory fixed-width replay exited 1 after 28.91 seconds. The checked subdivision keeps both halves. [Failed exploratory run](replay/conservative-contact.log) · [Fixed-group repro](replay/failed-fixed-group.log)

The C++ executable checks \(3\le a\le8\) through 999. The \(a\ge9\) scalar checks through 2499 run in the Python short-core script. The analytic estimates beyond those ranges are separate mathematical obligations, as is verifying that the C++ formulas bound actual families.

## Lean and CI

From the Lake root, use a fresh `AUDIT_BUILD`. The replay script follows every local import from its configured roots and prints the module order. The endpoint program checks the actual type, both extremal directions and the transitive axioms. The `--bridges-only` option is for local partial audits and includes the lower-bound checks at 820, 999 and 1000.

~~~sh
export AUDIT_BUILD="$(mktemp -d)"
export AUDIT_ROOTS='Nonstarred.Cutoff820.Replacement Nonstarred.Cutoff820.Arithmetic Nonstarred.Cutoff820.FixedGap Nonstarred.Cutoff820.Coverage Nonstarred.Cutoff820.JointCharges Nonstarred.Cutoff820.StockComparisons Nonstarred.Cutoff820.LargeExclusiveSplit Nonstarred.Cutoff820.TwelveGap Nonstarred.Cutoff820.DivisorContact Nonstarred.Cutoff820.CrossContactGeometry.Unoriented Nonstarred.Cutoff820.CrossContactGeometry.IntervalStock Nonstarred.Cutoff820.ShortCore820.ExactException Nonstarred.Cutoff820.ShortCore820.FiniteCount Nonstarred.Cutoff820.ShortCore820.ResidueWindow Nonstarred.Cutoff820.DivisorBudget.Core Nonstarred.Cutoff820.CoreThreshold.Uniform Nonstarred.OneSidedAssemblyLean.CenterAnchor'
lake env python3 Nonstarred/Cutoff820Audit/replay_lean.py
lake env python3 Nonstarred/Cutoff820Audit/check_endpoint.py
~~~

The existing `verify-nonstarred.yml` workflow now replays the verified bridge modules alongside the earlier cutoff. The new `verify-nonstarred-820.yml` has an arithmetic job, a clean kernel and endpoint job, and a final gate requiring both. The final gate is expected to reject the current state because the unconditional proof module is still missing. Remote GitHub Actions were not run as part of this local audit. The supplied prior CI axiom receipt covers the earlier theorem only. [Earlier cutoff receipt](replay/inherited-cutoff-axioms.log)

The manuscript was compiled with `tectonic -X compile --outdir /tmp/e272-820-manuscript Nonstarred/Cutoff820Audit/MANUSCRIPT_820.tex` from the Lake root. [Build log](replay/manuscript-build.log)
