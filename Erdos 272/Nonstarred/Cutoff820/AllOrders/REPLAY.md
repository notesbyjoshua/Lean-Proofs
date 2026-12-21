# All-orders verification record

## Accepted 820 endpoint

[Commit a5e395deda1029a7d20dc0afd38afd649930cf98](https://github.com/notesbyjoshua/Lean-Proofs/commit/a5e395deda1029a7d20dc0afd38afd649930cf98) passed [run 50700963354](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50700963354). All four jobs passed. The [companion run](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50700963329) also passed. The researcher can reproduce the full run from this commit with the repository's verify-nonstarred-820.yml workflow. The [generation step](Normalized/README.md#full-direct-and-wide-proof-inputs) is necessary on a fresh checkout.

The kernel job built 492 local modules including all 78 generated modules, then ran 625 milestone queries. Its endpoint gate checks the uniform existence and upper bound statements over the original predicate and specializes the result at 820, 999 and 1000. The separate regression checks instantiate 821, 841, 1349, 1350, 14399, 14400, 1219999 and 1220000. The endpoint gate, admissibility definition and pinned dependencies were unchanged.

The [kernel job log](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50700963354/job/156449490930) contains the following output. The archived [kernel artifact](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50700963354/artifacts/17400677177) also contains generated source hashes, the module closure, the endpoint checks and the milestone and regression logs.

~~~text
'Erdos272.Nonstarred.upper_820_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.Nonstarred.exact_cutoff_820' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Earlier verification records

The following notes are chronological. Earlier references to an absent Main module or an open endpoint predate the accepted run.

The archive is retained as [all820](all820). SHA-256 digests of the inputs and output follow.

| Item | SHA-256 |
| --- | --- |
| ZIP | d2a9e3228be3173bfd1ae7288926902fd0ad6ce451f8d9cabbfec002db84ff05 |
| Separate Markdown and archived README | 0f22874b4bdeb729cfbfbd91131709022e9922742159ce4f2171d87432439bec |
| Both local replays and archived replay.txt | 73009aa18c6b71a77033c90af003d22a994f2eaf6c0e710ba70fa7650c968623 |

Run the following from this directory on the audited Mac. The SDK include path compensates for local header discovery. The original run.sh uses Clang through the system g++ driver and undefined-behavior sanitization. The second command changes only the compiler flags and driver, using GCC 15 with signed overflow traps and library assertions. Run with Python assertions enabled.

~~~bash
cd all820
out=../../../../.lake/gap-audit
mkdir -p "$out"
CPLUS_INCLUDE_PATH="$(xcrun --show-sdk-path)/usr/include/c++/v1" bash run.sh > "$out/all-ubsan.log"
cmp replay.txt "$out/all-ubsan.log"
sed 's/g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all/g++-15 -std=c++17 -O3 -ftrapv -D_GLIBCXX_ASSERTIONS/' run.sh | sed 's/cd "$(dirname "$0")"/:/' > "$out/all-run.sh"
bash "$out/all-run.sh" > "$out/all-replay.log"
cmp replay.txt "$out/all-replay.log"
~~~

Both runs passed, including the continuity checks on the inclusive board groups. This reproduces the same algorithms under two toolchains. It does not independently implement every bound.

| Range or comparison | Result |
| --- | --- |
| 820–999 direct | 45 groups, 69,672 intervals |
| 1,000–14,399 bridge | 187 groups, 35,449 intervals |
| At least 14,400 | 41,634 normalized rectangles |
| Large omission, few short rows | 329 rational boxes plus analytic cases |
| Intermediate many-short comparison | 2,570 and 406 rational boxes |
| Pitch excess | All nine columns pass |

To repeat the sensitivity checks, work on temporary copies of direct.cpp and bridge.cpp. For the first test replace the condition on k and pl in the second length test by false. For the second test start again from the original and replace the assignment z0=max(z0,n-j) by z0=n. Compile with the GCC flags above and feed the output of gen7.py to direct and generate.py to bridge. Both weaker versions fail. See [audit](AUDIT.md) for the first failures.

The Lean checks use 4.19.0 with existing project dependencies. Targeted commands from the project root follow. The relevant new modules contain no admitted steps. No whole-project clean build was performed.

~~~bash
out="$PWD/.lake/gap-audit"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for d in .lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$PWD/$d"; done
for m in Nonstarred/TransversalReduction Nonstarred/EndpointAnchors/EndpointBounds; do
  mkdir -p "$out/$(dirname "$m")"
  lean -s 65536 -j 1 -DElab.async=false -DwarningAsError=true -o "$out/$m.olean" "$m.lean" || exit 1
done
for pair in LargeOmitter/{Cover,Bridge,Bounds,Dense,Residues,Missing,Collapse,Intervals} AllOrders/{Cuts,Clipped,Layers,Tracks,Selection,Packing,Payments,Jain,Contacts,Shared,Average,HighEdge,Degrees,TripleGraph,Wings,FinalRange,LastBranch,Geometry,Intrinsic,TripleStock,FamilyPrices,SieveLines,SieveCover,PricePartitions,Branches,DenseStock,DenseBranch,LowClique,RunIndex,RunCover,Rank,BlockCount,LowCount,Deficiencies,RankReduction,PitchSum,PitchPacking,SingleCore,DoubleStep,FewScalar,CutFamily,Enclosure,Compensate,Primitive,PrimeTail,Crossing,Rectangle,PrimitiveBound,PitchGrid,Completion,GridSupply,SievePitch,SafePacking,FamilyPitch}; do
  m=Nonstarred/Cutoff820/$pair
  mkdir -p "$out/$(dirname "$m")"
  lean -s 65536 -j 1 -DElab.async=false -DwarningAsError=true -o "$out/$m.olean" "$m.lean" || exit 1
done
~~~

## Part 6 milestone replay

Use the same LEAN_PATH and build directory as above. The generated data can be independently reconstructed from the template using Python 3. Changes in data are checked against the recurrence by Lean. Each block covers 15 consecutive left-arm lengths.

~~~bash
ao=Nonstarred/Cutoff820/AllOrders
python3 "$ao/make_pitch.py"
git diff --exit-code -- "$ao/PitchData.lean"
for name in SlotCounts PitchData FirstColumn HighOmitter; do
  lean -s 65536 -j 1 -DElab.async=false -DwarningAsError=true \
    -o "$out/$ao/$name.olean" "$ao/$name.lean" || exit 1
done
~~~

The all-orders workflow now checks the arithmetic transcript separately from the older audit. The endpoint test itself is unchanged. The additional regression script checks eight more specializations once the endpoint is available.

For the residual dense range and parity estimates, follow the four modules above with the following commands. The milestone dependency audit imports the combined module into a fresh Lean process. Use a clean staged closure for the final endpoint audit.

~~~bash
for name in DenseChecks DenseResidual OddContact OddBudget EvenStock PositiveWings EnclosureArea DensePrice DenseGeometry DriftData Drift MiddleData ColumnTail ColumnData ColumnScan Pitch83 OmitterStock StockArea PivotStock AlignedStock StockLengths AreaScale ScaleCosts ScaleBoxes RootedStock StockSeries MiddlePrice MiddleStock FirstEstimate MiddleWindow CastCosts ReferenceStock ReferenceWindow BoxTerms BoxCover Grid GridData GridArea GridSum GridBounds ReferenceCertificates AnchorSlots SmallChecks SmallStock SmallBudget SmallBranches TripleDeficit TriplePayment OrdinaryTriples Occupation FewBudget FewCeiling RemainingCases LossChecks LossBound LossPrice Charge FarDivisor FarLines FarPrice LabelOverlap ExceptionalCount FewRange FewHigh Residual MixedSlots MixedWeight OffIntervals JointIntervals ArmScalar ArmSite ArmSlots ArmStep ArmSeries NonunitArm FewGrid FewData FewStock FewCost FewCover FewScale FewFinish FewNat LargeCase SupportOrder ContactSeries FirstWeight SmallWindow WeightedContacts ClippedPairs BridgeKeys BridgePairs BridgeSpan BridgeTests BridgeStock; do
  lean -s 65536 -j 1 -DElab.async=false -DwarningAsError=true \
    -o "$out/$ao/$name.olean" "$ao/$name.lean" || exit 1
done
AUDIT_BUILD="$out" python3 -B Nonstarred/Cutoff820Audit/check_part6.py
~~~

The clean replay uses two dependency workers, each with one Lean elaboration thread, a 64 MiB stack and asynchronous elaboration disabled. To isolate the scalar checks from the first failed push, use an empty AUDIT_BUILD and set AUDIT_ROOTS to the two modules Nonstarred.Cutoff820.CoreThreshold.SideScalar and Nonstarred.Cutoff820.CoreThreshold.WideScalar. Both import StrictScalar. The limited replay does not check the endpoint.

The check_part6.py query now requests 238 axiom reports, including all nine pitch columns, first_estimate, second_estimate, dense_middle_obstruction and the scaling inequalities. These checks establish intermediate theorems only. Acceptance still requires check_endpoint.py with Main present.

To regenerate the two additional finite verifiers before the loop, run the following from the project directory.

~~~bash
(cd Nonstarred/Cutoff820/AllOrders && python3 -B make_columns.py)
git diff --exit-code -- Nonstarred/Cutoff820/AllOrders/{MiddleData,ColumnData}.lean
~~~

The generator uses only Python integer operations. The separate DriftData verification checks the scaled sieve errors in blocks of 50. A full staged replay still starts from the explicit workflow roots.

The fixed-step arithmetic check is separate from the archived transcript. Run from the project directory.

~~~bash
python3 -B Nonstarred/Cutoff820/AllOrders/reference_boxes.py
python3 -B Nonstarred/Cutoff820/AllOrders/reference_boxes.py --tree | awk '{print NF}'
~~~

Expected rows give parity, successful leaves, discarded leaves, largest normalized excess and maximum depth.

~~~text
False 2414 0 -70133774821/900280174510080000 45
True 380 0 -14216539/290734080000 15
~~~

The second command counts 4,827 and 759 preorder tokens respectively. Each split has two children. The tree generator supplies untrusted data. Regenerate the exact inputs from the project directory with

~~~bash
python3 -B Nonstarred/Cutoff820/AllOrders/make_grid.py
git diff --exit-code -- Nonstarred/Cutoff820/AllOrders/GridData.lean
~~~

The declarations pass_true and pass_false (namespace Reference.Grid) are checked by kernel reduction. ReferenceCertificates proves both the full coverage theorem and dense_upper.

### Complementary branch checks

The loop also stages the elementary small-omitter counts, the occupancy estimates and the two sieves. The finite proofs in SmallChecks, LossChecks and GridData use kernel reduction. No additional numerical input file is required for the two sieves. The joint axiom query includes BridgeTests and BridgeStock and checks the declarations transitively against the same allowlist as the endpoint.

For the dense milestone at commit 5e870f12b0aacf1856f65c0f07770ac12e42bccd, [run 50597901613](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50597901613) passed the two arithmetic jobs, clean build and milestone audit. The unconditional endpoint step and overall gate failed. The Main module is absent.

[Run 50601292465](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50601292465) at 396aff7d3bad495c689f324a9ae9af3a07018ece passed the two arithmetic jobs and the pre-endpoint kernel steps. The endpoint step and gate failed. This run predates the large-omitter closure.

### Large-omitter verification

From the project directory regenerate the untrusted integer witnesses with

~~~bash
python3 -B Nonstarred/Cutoff820/AllOrders/make_few.py
git diff --exit-code -- Nonstarred/Cutoff820/AllOrders/FewData.lean
~~~

The local regeneration returned `direct and joint leaves [256, 950]` with identical output. Few.passed uses kernel reduction and has no axioms. Few.covers proves the full domain. The staged audit through LargeCase checked 186 names, four axiom-free and the rest within the allowlist. In particular nonunit_arm, large_upper and small_only each depend on [propext, Classical.choice, Quot.sound].

### Small-omitter verification

The six additional roots from SupportOrder to ClippedPairs passed the local Lean checks with warnings treated as errors. The local milestone queries are split into the first 186 and the last 19 names. The corresponding workflow checked all 205 in one import. The latter group includes small_obstruction, gap_price, clipped_total, chain_deficit, prime_power_deficit and clipped_obstruction. The explicit PairPrice hypothesis of clipped_total remains a mathematical obligation even when its axiom check passes. Main.lean is absent and the endpoint requirement remains in force.

### Fixed-pair and minimum-row replay

[Run 50605875744](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50605875744) at 07d66fb07750d569428718f16638617f3292092a passed both arithmetic jobs and the kernel steps before the endpoint. The endpoint and gate failed. This predates bridge_pairs.

The extended arithmetic job retains the archived direct and bridge programs and also runs the following command from this directory. On macOS with the system Clang driver use the SDK include path shown above.

~~~bash
unset PYTHONOPTIMIZE
python3 -B minimum_replay.py
~~~

The script builds a temporary variant of the direct comparison, reusing the stock, low-count and price functions and the seven-column price generator. It checks both minimum-row alternatives for each order separately. It requires consecutive coverage and an exact total. Local result with undefined-behavior sanitization enabled:

~~~text
Minimum-row comparison passed for 180 orders, 501529 intervals
~~~

The new comparison uses the positive parts after the span refinement. It does not enumerate divisor ideals. This computation supplies evidence for the numerical strategy only. No Lean proof takes its output as a hypothesis.

### Scaled comparison and the divisor bound

[Run 50620278494](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50620278494) at 1490e071d7cef3cea2686c83a0b6421c4549e553 passed both arithmetic jobs and the pre-endpoint kernel checks. Its endpoint and overall gate failed. That run predates the scaled proof.

The Lean calculation differs from the archived scaled.py comparison. The fixed slope is 9/10. The weight multiplier is nonnegative on indices 30–120 and vanishes at 120. Indices below 54 need no intrinsic price. All 91 rational inequalities are checked by Scaled.passed. Scaled.totals proves the three divisor sums by kernel evaluation, and Scaled.data_eq identifies the evaluated recurrence with the prime-factor count and Euler totient on its full domain. Scaled.small_runs checks the four run values 402, 481, 576 and 677. These checks do not use data from the archive.

The staged local checks use the project toolchain with a single Lean process per module and the following options.

~~~bash
lean -s 65536 -j 1 -DElab.async=false -DwarningAsError=true -o "$AUDIT_BUILD/$module.olean" "$module.lean"
~~~

Here module is the slash-separated path without the extension. The staged directory precedes the existing build and dependency directories in LEAN_PATH. With these modules in the closure, run the milestone check from the project directory.

~~~bash
python3 -B Nonstarred/Cutoff820Audit/check_part6.py
~~~

Local result for the scaled and finite geometry update: 16 new modules and the revised FewBudget passed strict compilation against the staged dependencies. The milestone audit covered 291 distinct declarations in two groups, 282 through finite_label and the scaled theorem, then nine more finite estimates with the final imports. The second group used the same check_axioms and the names missing from the first output, including declarations without any axiom dependencies in the set of previously checked names. The combined list is in check_part6.py for the clean CI build.

~~~text
'Erdos272.Nonstarred.upper_scaled_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.Nonstarred.exact_cutoff_14400' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

This verifies the new 14,400 theorem locally. The 820 endpoint still has no Main module. The earlier arithmetic replay remains independent.

## Short-cut comparison and the finite prices

From this directory, with assertions enabled, run the arithmetic comparison as follows. On Linux omit the SDK setting.

~~~bash
unset PYTHONOPTIMIZE
CPLUS_INCLUDE_PATH="$(xcrun --show-sdk-path)/usr/include/c++/v1" python3 -B short_cut_replay.py
~~~

The new comparison uses the two minimum-size alternatives on both ranges and the boundary estimate from [AUDIT](AUDIT.md#cut-labels-and-the-boundary-estimate). It checks that the generator agrees with the 156 packed price rows, checks both inequalities defining the integer triangular inverse whenever it is used, and enforces consecutive coverage. The direct range uses seven columns and the span correction. The bridge range uses five columns and the unrestricted correction. The code compiles temporary sources with undefined-behavior checks and leaves the archived programs untouched.

~~~text
direct passed 180 groups and 524166 intervals
bridge passed 169 groups and 63413 intervals
~~~

For the formal checks use the staged build and check_part6.py described above. The added roots are FiniteStock, FiniteFormula, FiniteCuts, FiniteResidue, FiniteCaps, FiniteData, FinitePrices, FiniteIntervals and FiniteLow. Rebuild FiniteAssembly after its dependencies and before FiniteLow. The order of the roots in the workflow does not prescribe dependency order. The price checks use decide +kernel. The external arithmetic comparison does not supply a theorem to Lean.

### Local milestone audit on 2026-12-20

Base commit f77795e05b47e8a3451ccea7f801702a71b22c5e, with local changes on codex/part6-high-omitter. No push or new CI run. The nine new Lean modules and revised FiniteAssembly compiled with synchronous elaboration, one thread and warnings treated as errors. The staged milestone audit covers 366 distinct declarations across five groups. It retains the earlier 291, checks 53 stock, price and interval declarations, checks ten additions and the revised finite_pitch, then checks twelve selection and summation declarations. The combined check_part6.py query is configured for the workflow.

~~~text
'Erdos272.Nonstarred.Cutoff820.AllOrders.ordinary_union_stock' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.Nonstarred.Cutoff820.AllOrders.Fees.table_price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.Nonstarred.Cutoff820.AllOrders.finite_low' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

This is an incremental local audit. Main.lean remains absent, so the full endpoint test cannot pass. No clean endpoint run or 820 result is claimed.

## December 20, integer interval replay

Base 991eb318fb1800dc6a2464197325d479c324766f, with local changes on codex/part6-high-omitter. The archived all820 sources still agree with d66ef6a. The initial 983 trees regenerated identically in a temporary directory after the generator variable `ratio` was renamed to avoid a conflict with std::ratio on macOS. All 983 endpoint comparisons, 669 headers and the old supply checks were also checked by the kernel. This is a regression for the superseded tree format.

The active archive is [Normalized/Fiber](Normalized/Fiber). Reproduction instructions and the limits of each check are in [Normalized/README.md](Normalized/README.md). The original C++ replay ran under undefined-behavior sanitization. It produced

~~~text
485 price intervals, 27942 scalar orders, 225 nodes, 113 leaves, 485 board subranges, 1775 L calls
497 price intervals, 251613 scalar orders, 289 nodes, 148 leaves, 497 board subranges, 1752 L calls
~~~

The independent scalar replay reads individual low bounds and raw contact numerators from a temporary instrumented copy. It shares the original geometric calculations and uses the proved spare unit for short rows. The branch counts from this replay are

~~~text
982 {'empty': 0, 'prefix': 13242, 'constant': 209231, 'affine': 57082}
~~~

For the requested path checks there were 20 price intervals each at (820,21,21) and (821,21,22), ten at (1000,23,23), eight at (820,10,10) and seventeen at (820,17,17). These counts include ancestor intervals. The kernel checks the structural conditions over all paths. These external counts do not measure kernel runtime.

The scalar replay also checks the 514 headers over 212,514 board visits, including the nodes without intervals. The statement about stock in the structural checks is only about ordinary stock. A later staged proof in FiberHeaders checks all genuine-stock headers for the direct tree. The wide comparisons remain open in Lean.

The new modules were checked incrementally with Lean 4.19.0 against .lake/gap-audit and the pinned dependencies. All eighteen compiled with no diagnostics using the following options.

~~~text
-s 65536 -j 1 -DElab.async=false -DwarningAsError=true
~~~

The independent [kernel smoke test](Normalized/ScalarProbe.lean) used `decide +kernel` on one extracted record for each requested path. The first two samples use the same record at different board sizes. All five queries reported only propext. Neither the sample inputs nor the remaining orders are certified by this test.

The incremental staged audit of the eighteen modules and their earlier milestones passed on the same base. The 485 distinct queries include 119 additions. Six reported no dependencies. The other 479 used only subsets of propext, Classical.choice and Quot.sound. Examples from the output follow.

~~~text
'Erdos272.Nonstarred.Cutoff820.AllOrders.fiber_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.certificate_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.far_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos272.Nonstarred.exact_cutoff_14400' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

This run used the existing local staged closure. A fresh closure build and the unconditional endpoint check are separate. The latter still requires a proof of exact_cutoff_820 in Main.lean.

### Cut, packing and direct stock checks

The cut and packing modules used the same strict options. The independently calculated pitch totals came from running the two checks against the same untrusted table extract, in AllOrders.

~~~bash
python3 -B Normalized/tables.py > "$AUDIT_BUILD/fiber-tables.jsonl"
python3 -B Normalized/check_tables.py < "$AUDIT_BUILD/fiber-tables.jsonl"
python3 -B Normalized/check_pitches.py < "$AUDIT_BUILD/fiber-tables.jsonl"
python3 -B Normalized/direct_rates.py | diff -u FiberDirect.lean -
~~~

~~~text
Distinct (n,a) tests 3600 85431
Failed with one direct gap ceiling [(821, 21), (829, 19), (829, 20), (829, 21), (829, 22)]
{'records': 982, 'selected': 3527, 'pitches': 298548}
~~~

The second line reports a deliberate test of a weaker proposed bound. The split at board size 840 passed. The active computation uses no such weakening. Direct headers are now proved by the kernel with the exact gap maxima. The check of each threshold includes zero entries for unused orders. Individual interval comparisons still require certificates.

A preliminary timing probe attempted the unsplit gap recursion and grouped stock calculation in one process. I stopped the probe under memory pressure. The replacement checks use bounded runs, the three representative gaps and a separate inclusion proof. The probe is outside the proof closure.

### Final local staged audit

All thirty new proof modules compiled with warnings treated as errors. The 485-query run above plus the 46 additional outputs from the cut, packing, gap, header and assembly modules give 531 distinct declarations. I checked the exact set of names against the expanded check_part6.py list and checked every reported dependency against the existing allowlist. This was an incremental staged run. The current workflow also includes the expanded list for a clean build. Neither a fresh full closure nor acceptance of an unconditional 820 endpoint is claimed.

~~~text
'Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.lower_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.selected_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.max_gap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.direct_headers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos272.Nonstarred.Cutoff820.AllOrders.Normalized.Fiber.exact_of_numbers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
~~~

### Row certificate replay

The staged local audit reached 596 declarations through RowPackets. It included the wide budget checks and the first-column and four selected pitch certificates. Local compilation of RowCache and RowTwo was interrupted. Their GitHub replay is [9c347c7](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50693744269).

The [full candidate at d12cd3c](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/50694613287) adds RowFast and RowComplete. Before replaying the closure, materialize the generated source as described in [Normalized/README](Normalized/README.md#full-direct-and-wide-proof-inputs). The generated files are ignored by Git. The kernel job regenerates them at the tested commit, includes Main in its roots and records the hashes in generated.sha256. The same check_endpoint.py still requires the uniform lower and upper bounds and audits the final axiom dependencies. Its regression script tests eight boundary orders.

The direct and wide inputs have 26,907 and 248,545 scalar visits respectively, in addition to 4,103 visits already covered by RowOne. These counts describe the inputs. Successful generation alone cannot establish the mathematical statements.

The 9c347c7 runner printed the four successful RowCache queries before receiving a shutdown signal. The d12cd3c job also checked those queries, then reported two failures in RowFast. The next version uses the precomputed divisor data for the two small contact caches as well, keeping the same mathematical excess equalities. Its proof must be checked again.
