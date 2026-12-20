# Finite replay for the small-omitter branch

The active data are in Fiber. The original 983-interval files in this directory remain an independent regression for closed endpoints and the old normalized supply bound. Each pair of trees is used separately. Their record formats are incompatible.

Run from AllOrders with the pinned project toolchain.

```bash
set -euo pipefail
python3 -B Normalized/encode.py --fiber | diff -u FiberData.lean -
python3 -B Normalized/encode.py | diff -u NormalizedData.lean -
bash Normalized/Fiber/replay.sh all820
```

The four source files, two trees and shell script in Fiber are from CODEX_820_982_REPLAY.zip. On the local Mac the compiler needed the C++ headers from the SDK. For that setup, first run

```bash
export CPLUS_INCLUDE_PATH="$(xcrun --show-sdk-path)/usr/include/c++/v1"
```

The encoder is untrusted. The Lean kernel checks the proposed domains, height clipping, splits, price continuity, end conditions, stage and mask restrictions, ordinary stock comparisons and first-weight comparisons. The newer interval data carry no cap arrays, gap prices or scalar witnesses. FiberTree therefore explicitly requires a semantic proof for each interval and a budget proof for each label. The C++ output has no role in a Lean proof.

For a fixed order n the ordinary price is M P / n², where M = 10⁹. The lower endpoint of a child equals the upper endpoint of its parent's last verified interval. The internal predicate `suffix` permits equality at zero, where a prefix may cover nothing. At positive inherited prices the exact point of equality has already been covered. The integer comparison may still include both endpoints.

A skipped deletion level inherits a later cap by inclusion of the actual owner sets. With no selected level left, the initial first-contact bound is a safe fallback. The minimum with the current Y then gives the current Y. No monotonicity of a numerical clique bound is needed.

The original 983-record verification checks constant or affine endpoint inequalities against the supplied coefficients. The newer 982-record verification must instead check each nonempty interval of ordinary counts at each order. Neither tree by itself proves the theorem.

## Additional arithmetic check

```bash
python3 -B Normalized/tables.py | python3 -B Normalized/check_tables.py
```

The first command instruments a temporary copy of audit.inc. It exports all seven contact numerators and the individual selected caps before the suffix minimum. The second command independently evaluates grouped step stocks, direct gap maxima, integer prices, both stages and the final comparisons. The header budget here uses the spare unit from the short-row bound. The original checker reserves one additional unit.

The grouped Python evaluation and the Lean definition of `allowance` implement the same mathematical formula. No Python output is assumed in Lean. Any replacement data must still satisfy `WeightOK`, the selected low-count inequalities, and the integer comparisons.

## Scalar smoke test

ScalarProbe.lean contains fixed samples extracted for five paths of the newer calculation. Each sample is one numerical comparison at an order, with arrays of untrusted upper bounds packed in base 2³². The file imports FiberBudget. It can be replayed against the staged closure with

```bash
lean -s 65536 -j 1 -DElab.async=false -DwarningAsError=true Normalized/ScalarProbe.lean
```

This tests the kernel cost and semantics of compareAt. The samples certify neither the inputs nor any individual order. Each path can contain many other records.

## Independent pitch replay

From AllOrders, pass the same JSON lines to the pitch regression.

```bash
python3 -B Normalized/tables.py | python3 -B Normalized/check_pitches.py
```

The checker recomputes the two stock losses, the maximum missing stock on the board range, and each selected cap before the suffix minimum. It checks the stock and triangle predecessors and uses the integer packing bounds from the Lean development. The output for this archive is 982 records, 3,527 selected bounds and 298,548 individual pitches. These counts measure an external regression only.

## Kernel-checked direct budgets

Regenerate the proposed lower bounds from AllOrders with

```bash
python3 -B Normalized/direct_rates.py | diff -u FiberDirect.lean -
```

FiberRanks and FiberGap reduce the gap maxima to two representatives per order. FiberRate proves the stock sum identity, and FiberDirect checks 21 threshold functions at all 180 orders. A function is zero where no node requests its threshold. FiberHeaders verifies coverage against the tree. These checks concern the header budget before the individual price intervals.

## Wide headers and contact checks

From AllOrders, verify the generated wide tables against the tracked Lean source.

```bash
python3 -B Normalized/wide_base.py | diff -u WideBase.lean -
python3 -B Normalized/wide_plans.py | diff -u WideData.lean -
python3 -B Normalized/tables.py | python3 -B Normalized/check_contacts.py
```

The first two compare the untrusted proposals with the exact input to the kernel proofs. WideBase checks the shared stock at every order. WideData checks each run of each proposed plan. WideHeaders verifies their coverage of the wide tree.

The last command checks 6,874 raw weights using a common list of 48 possible divisors. Add `--thresholds` to the last command to print the board size, column, contact count, threshold and excess sum for each requested price. The program checks every column, including unused ones. It provides an external regression for the numerical values and does not establish WeightOK in Lean.

## Selected pitch certificates

From AllOrders, the following reproduces the four selected caps in RowPackets.

```bash
python3 -B Normalized/tables.py | python3 -B Normalized/pitch_data.py 1 5 486 | diff -u RowPackets.lean -
```

Rows are numbered from zero with the direct rows first. Row 1 uses the rooted stage and rows 5 and 486 use the common stage. The generated statements carry the full box and interval as indices. Reordering a file cannot justify a bound for a different box. Every theorem requires the table entry to equal the checked cap. The kernel proves that the resulting value suffices over the entire range. Other row indices can be supplied to the generator for additional batches.

## Full direct and wide proof inputs

The proposed endpoint imports Generated.Direct and Generated.Wide. To
materialize the input modules from a clean checkout, run from AllOrders

```bash
set -euo pipefail
python3 -B Normalized/tables.py | python3 -B Normalized/build_rows.py
```

This is also a step in the GitHub Actions kernel job. The Generated
directory holds derived Lean source. The workflow records source hashes
for reproducibility. The kernel still has to elaborate the proofs, and
the endpoint gate checks the actual type and transitive dependencies.

The untrusted generator supplies 48 divisor records, packed contact
values by gap, thresholds and excesses, selected pitch witnesses, and
scalar comparisons. The row theorems refer to the original box, budget
and interval. A hash bucket narrows the lookup by the lower price. Lean
compares the full record before accepting a hit. Empty and first-only
intervals need no entry in these tables.
