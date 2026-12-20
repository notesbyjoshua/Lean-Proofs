# All-orders verification record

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
for name in DenseChecks DenseResidual OddContact OddBudget EvenStock PositiveWings EnclosureArea DensePrice DenseGeometry DriftData Drift MiddleData ColumnTail ColumnData ColumnScan Pitch83 OmitterStock StockArea; do
  lean -s 65536 -j 1 -DElab.async=false -DwarningAsError=true \
    -o "$out/$ao/$name.olean" "$ao/$name.lean" || exit 1
done
AUDIT_BUILD="$out" python3 -B Nonstarred/Cutoff820Audit/check_part6.py
~~~

The clean replay uses two dependency workers, each with one Lean elaboration thread, a 64 MiB stack and asynchronous elaboration disabled. To isolate the scalar checks from the first failed push, use an empty AUDIT_BUILD and set AUDIT_ROOTS to the two modules Nonstarred.Cutoff820.CoreThreshold.SideScalar and Nonstarred.Cutoff820.CoreThreshold.WideScalar. Both import StrictScalar. The limited replay does not check the endpoint.

The check_part6.py query now requests 52 axiom reports, including geometric86, spaced_stock, step_two_exclusion and dense_three_eighths. These checks establish intermediate theorems only. Acceptance still requires check_endpoint.py with Main present.

To regenerate the two additional finite verifiers before the loop, run the following from the project directory.

~~~bash
(cd Nonstarred/Cutoff820/AllOrders && python3 -B make_columns.py)
git diff --exit-code -- Nonstarred/Cutoff820/AllOrders/{MiddleData,ColumnData}.lean
~~~

The generator uses only Python integer operations. The separate DriftData verification checks the scaled sieve errors in blocks of 50. A full staged replay still starts from the explicit workflow roots.
