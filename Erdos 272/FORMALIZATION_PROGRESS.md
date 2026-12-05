
# Erdős Problem #272: Formalization Progress

## 1. Result and verification status

**Status.** The full certificate replay and the set-theoretic statement audit passed.

The exact-value targets are

$$
\boxed{t(13)=82,\qquad t(14)=95.}
$$

The unconditional exact-value declarations for both cases
successfully compiled on December 4, 2026 (PST), using Lean
4.19.0 and Mathlib 4.19.0.

All 825 certificate modules were verified, and both final
theorems passed the automated type and axiom dependency audits.

The formal statement audit proves the same exact values for
families of subsets of `{1, ..., n}` using an independent
set-theoretic definition of an arithmetic progression.

The [reader's proof summary](Erdos272N=13and14summary.md) explains the lower
construction, rank reduction, and certificate coverage.

## 2. Mathematical obligations

| Obligation | Status |
| --- | --- |
| `lower` | Proved for both sizes. Explicit admissible families of cardinalities 82 and 95 are verified in `Optional/LowerBounds.lean`. |
| `star` | Proved for both sizes. Lean checks coverage, independence, and centered cardinality bounds for all 27 archived partitions. |
| `exceptional` | Proved for both sizes through verified packed anchor certificates. |
| `nine` | Proved for both sizes. `ErdosReplay/NineBounds.lean` supplies the 11 packed cases and covers starts 0–4 for $n=13$ and 0–5 for $n=14$ using `Fin`. Both `nine13_bound` and `nine14_bound` compiled successfully. |
| `rankReduction` | Proved for both sizes as `rankReduction13` and `rankReduction14`. The proof checks the signed kernel, bounds the active positive coordinates under `¬ Four`, and establishes that a nonzero dependence forces an exceptional or forced-nine configuration. |
| `four` | Proved for both sizes. The general checker soundness theorem `acceptsCore_sound`, all 797 core certificate acceptance declarations, and reflection-aware archive coverage compiled successfully. The resulting `archivedFourBound` discharges the four-core obligation. |
| `exact13` | Unconditional theorem compiled and passed the axiom audit. |
| `exact14` | Unconditional theorem compiled and passed the axiom audit. |
| `setExact13`, `setExact14` | Both set-theoretic theorems and both variants with nonempty members compiled and passed the axiom audit. |

All mathematical obligations required by the encoded exact-value
theorems have been discharged.

## 3. Proof architecture

### 3.1. Representation

Subsets of the ground set are represented by natural-number
binary masks below $2^n$.

The following lemmas establish the basic correspondence:

- `decodeMask_and`: bitwise AND corresponds to set intersection.
- `decodeMask_inj`: the decoding map is injective on bounded masks.
- `decodeMask_surj`: every subset has a corresponding bounded mask.

The arithmetic progression enumerator uses zero-based starts,
positive common differences, and positive lengths.

Excluding the empty set does not affect the extremal values
under consideration. If an admissible family contains the
empty set, it cannot contain any other member, since their
intersection would be empty. Such a family therefore has
cardinality at most one.

Lean proves the equivalence between the enumerated AP masks
and the independent predicate `NonemptyAP`.

### 3.2. Signed-incidence kernel

For a subset $S\subseteq[n]$, let $a_j(S)$ denote the number
of $j$-term arithmetic progressions contained in $S$.

Define

$$
g_n(S)=1-|S|+\sum_{j=2}^{n}\mu(j-1)a_j(S),
$$

where $\mu$ is the Möbius function.

For $n=13,14$, Lean verifies that

$$
g_n(S)\geq 0
$$

for every nonempty subset $S$, with equality precisely when
$S$ is an arithmetic progression.

Separating the positive and negative coefficients gives
incidence matrices $P$ and $Q$ satisfying

$$
(PP^{\mathsf T}-QQ^{\mathsf T})_{A,B}
=g_n(A\cap B).
$$

For an admissible family $\mathcal F$, every intersection of
distinct members is a nonempty arithmetic progression. Hence

$$
PP^{\mathsf T}-QQ^{\mathsf T}
=\operatorname{diag}(g_n(A):A\in\mathcal F).
$$

If $P^{\mathsf T}v=0$, then

$$
\sum_{A\in\mathcal F}g_n(A)v_A^2
=-\|Q^{\mathsf T}v\|^2.
$$

Both sides must vanish. Consequently, every such dependence
is supported entirely on arithmetic progression members
and annihilates all signed incidence features.

### 3.3. Expansion identities and membership audit

The five-term and nine-term expansion identities are verified
in `Optional/ExpansionRows.lean`.

For a $(2h+1)$-term arithmetic progression $W$, where
$h\in\{2,4\}$, let $l,r,c$ denote its left endpoint, right
endpoint, and center, respectively.

Writing $R(W)$ for its full incidence row, the expansion is

$$
\begin{aligned}
R(W)={}&R(W\setminus\{r\})
+R(W\setminus\{l\})\\
&-R(W\setminus\{l,r\})
+R(\{l,c,r\})\\
&-R(\{l,c\})
-R(\{c,r\})
+R(\{c\}).
\end{aligned}
$$

It is not assumed that every progression on the right-hand
side belongs to the original family.

Indeed, the unconditional membership claim fails for both
expansion formulas, even for maximal nonstarred families.

For $k=4$ or $8$, consider the three members

$$
P=\{0,\ldots,k\},\qquad
\{k,k+1\},\qquad
\{0,k+1\}.
$$

Their pairwise intersections are singletons and their total
intersection is empty. Any maximal admissible extension
contains $P$ but omits $\{0,\ldots,k-1\}$, since the latter
has empty intersection with $\{k,k+1\}$.

These counterexamples are checked in
`Optional/ExpansionMembership.lean`.

The valid replacement argument performs substitution in the
full feature space. Its incidence rows are triangular when
ordered by mask value, since every proper submask is smaller
than its containing mask.

Thus, a substituted dependence vanishes exactly when every
feature coordinate cancels, including coordinates indexed
by masks outside the original family.

### 3.4. Support reduction

`Optional/RankRows.lean` checks the finite classification
required under `¬ Four` and applies the substitution theorem
to the arithmetic progression rows of the family.

`Optional/RankSupport.lean` examines possible supports of
coefficients on five-term and nine-term progressions.

The argument uses two proved inference rules:

1. If a feature coordinate has a unique nonzero contribution
   in a substituted dependence, cancellation forces the
   corresponding feature mask to belong to the family.

2. If a subprogression of a known family member intersects
   every possible admissible trace inside that member,
   maximality forces the subprogression to belong to the
   family.

The finite support scan eliminates all five-term and
nine-term coefficients unless an exceptional or forced-nine
configuration occurs. Triangularity then eliminates the
remaining coefficients.

### 3.5. Rank reduction

`Optional/RankReduction.lean` verifies the signed kernel
and the rank argument for both ground-set sizes.

In the absence of four covered seven-term progressions,
the active positive features consist of:

- The empty feature.
- All pairs.
- At most three covered seven-term arithmetic progressions.

Their number is at most

$$
B(n)=1+\binom{n}{2}+3.
$$

If an admissible family has more than $B(n)$ members,
rank-nullity forces a nonzero dependence.

Combining the signed-incidence argument with the support
classification yields three exhaustive alternatives for
an oversized maximal nonstarred family:

1. An exceptional five-term configuration.
2. A forced nine-term configuration.
3. At least four distinct covered seven-term progressions.

The corresponding structural reduction theorems are
`rankReduction13` and `rankReduction14`.

## 4. Certified computational exclusions

### 4.1. Centered-family bounds

For a center $m\in[n]$, the centered-family bound is

$$
B_m(n)=1+\binom{n}{2}
+\left\lfloor\frac{\min(m-1,n-m)}{2}\right\rfloor.
$$

The 27 archived independent-color partitions establish
the corresponding bounds for all possible centers in
the two ground-set sizes.

In particular,

$$
B_m(n)\leq B(n).
$$

The verified centered-family bounds exclude oversized
families with a common element.

The anchor common-center leaf applies to a nonstarred
ambient family. The forced-nine bounds use the proved
centered-family bounds for starred families and the
anchor certificates for the remaining families.

### 4.2. Exceptional and forced-nine configurations

The exceptional and forced-nine alternatives are excluded
by packed anchor certificates.

`ErdosReplay/NineBounds.lean` establishes the forced-nine
bounds for both ground-set sizes.

The verification includes coverage of the possible starts
of nine-term progressions and the soundness of the
associated executable certificate checker.

All exceptional and forced-nine certificate modules
passed the final parallel verification.

### 4.3. Four-core configurations

A seven-term arithmetic progression is called covered
if it is contained in a member of the family.

There are eight seven-term arithmetic progressions
for $n=13$ and ten for $n=14$.

Reflection symmetry reduces exact covered-core masks
with at least four covered progressions to 91 and
437 equivalence classes, respectively.

The archive includes 797 core certificate trees,
covering all 528 reflection classes through exact masks,
partial masks, and membership-pattern subdivisions.

The certificates use:

- Compatibility graph coloring.
- Reflection symmetry.
- Candidate-pool restrictions.
- Maximality and nonstarredness requirements.
- Centered-family cardinality bounds.
- Static and dynamic quota constraints.
- Exhaustive membership-pattern branching.

The general theorem `acceptsCore_sound` proves that
successful replay of a core certificate establishes
the required mathematical upper bound.

The certificate generator is not a trusted proof
dependency: the generated certificates must pass the
verified executable checker.

## 5. Core checker formalization

### 5.1. Bit-level semantics

`Optional/CoreBits.lean` establishes:

- Membership and distinctness of the executable
  index enumerator.
- Exact counts for bounded masks.
- The semantics of `filterBits`.
- Agreement between the executable AP table and
  the mathematical AP table for both ground-set sizes.

### 5.2. Candidate-pool semantics

`Optional/CoreContext.lean` derives:

- Completeness and uniqueness of candidate pools.
- Exact compatibility adjacency.
- Static requirement witnesses.
- Correctness of the setup information for a family
  fitting the certificate header.

### 5.3. Static and dynamic quotas

`Optional/CoreContextQuotas.lean` identifies the packed
AP and qualification masks and proves:

- Static cardinality budgets.
- Dynamic cardinality budgets.
- Incremental pruning costs.
- Dynamic requirement witnesses.

The dynamic bookkeeping counts selected non-AP members
through a center by intersecting the selected mask with
the precomputed mask of non-AP candidates through
that center.

### 5.4. Local decision soundness

`Optional/CoreDispatcher.lean` establishes local
decision soundness for every supported node tag.

The checker uses the proved quota and cost bounds
before applying the corresponding node rules.

The quota branch explicitly checks the number of
qualifying colors outside its proposed hit set.

The legacy summed-quota tag `U` was removed from
the accepted format after checking that it occurs
in none of the 797 archived core trees.

### 5.5. Recursive checker soundness

`Optional/CoreTraversal.lean` proves the recursive
soundness theorem `acceptsCore_sound`.

This theorem converts acceptance by the executable
certificate checker into the mathematical bound for
every maximal nonstarred family fitting the
corresponding certificate header.

### 5.6. Archive coverage

`ErdosReplay/CoreBounds.lean` references every archived
core certificate through its Lean acceptance declaration.

The reflection-aware coverage checker combines the
individual certificate bounds to establish

`ErdosReplay.archivedFourBound`.

The full archive, including all 797 core certificate
acceptance declarations, successfully compiled during
the final parallel GitHub Actions verification.

## 6. Verification statistics

| Component | $n=13$ | $n=14$ | Total |
| --- | ---: | ---: | ---: |
| Core certificate trees | 91 | 706 | 797 |
| Exceptional and nine-term certificate trees | 12 | 16 | 28 |
| Total packed certificate trees | 103 | 722 | 825 |
| Exact-core reflection classes covered | 91/91 | 437/437 | 528/528 |
| Centered-family partitions | 13 | 14 | 27 |
| Search nodes | 936,436 | 20,207,383 | 21,143,819 |

These are archive statistics rather than a new
performance benchmark.

The packed certificate data were compared against
the original text certificates. The independent
C++ replay and the Lean certificate checker provide
distinct verification layers.

All 825 certificate modules passed the final Lean
verification.

## 7. Final verification and axiom audit

**Status: PASSED**

On December 4, 2026 (PST), the full parallel
verification successfully compiled both unconditional
exact-value theorems.

### 7.1. Verification environment

- Lean: 4.19.0
- Mathlib: 4.19.0
- Verified commit: `99e1d820c53e4f6a0b06f771bfd190a5b740d0c0`
- Workflow: `Verify Erdos 272 in parallel`
- Certificate shards: 12
- Certificate modules: 825
- Final audit completion: December 4, 2026, approximately
  8:30 PM PST (December 5, 2026, 04:30 UTC)

Verification records:

- [Verified commit](https://github.com/notesbyjoshua/Lean-Proofs/commit/99e1d820c53e4f6a0b06f771bfd190a5b740d0c0)
- [Successful workflow run](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/47466767193)
- [Final verification job](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/47466767193/job/145541407882)
- [Final proof audit artifact](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/47466767193/artifacts/15915328225)

### 7.2. Verification results

| Verification component | Result |
| --- | --- |
| Mathematical proof modules | PASS |
| Lower-bound witnesses | PASS |
| Centered-family bounds | PASS |
| Signed-incidence rank reduction | PASS |
| Exceptional configuration exclusions | PASS |
| Forced-nine configuration exclusions | PASS |
| General certificate checker soundness | PASS |
| Certificate shards 0–11 | PASS |
| All 825 certificate modules present exactly once | PASS |
| Archive compilation and coverage | PASS |
| Unconditional $n=13$ theorem | PASS |
| Unconditional $n=14$ theorem | PASS |
| Final theorem type checks | PASS |
| Axiom dependency audit | PASS |

The final job reported:

```text
All 825 certificate modules present exactly once across shards.
```

The final job restored the compiled mathematical
and certificate artifacts, compiled the archive,
and checked the unconditional exact-value theorems.

### 7.3. Final theorem declarations

`ErdosReplay/Exact.lean` imports the combined
mathematical proof and the verified core bounds.

The complete final declarations are:

```lean
import «Erdos272N=13and14»
import ErdosReplay.CoreBounds

namespace Erdos272

theorem exact13 : ExactValue 13 82 :=
  exact13_of_four
    (fun _ hv hm hs hf =>
      ErdosReplay.archivedFourBound
        (Or.inl rfl) hv hm hs hf)

theorem exact14 : ExactValue 14 95 :=
  exact14_of_four
    (fun _ hv hm hs hf =>
      ErdosReplay.archivedFourBound
        (Or.inr rfl) hv hm hs hf)

end Erdos272

#print axioms Erdos272.exact13
#print axioms Erdos272.exact14
```

Both declarations compiled successfully.

The final verification additionally checked the
exact types using:

```lean
example : Erdos272.ExactValue 13 82 :=
  Erdos272.exact13

example : Erdos272.ExactValue 14 95 :=
  Erdos272.exact14
```

Both examples compiled without additional hypotheses.

### 7.4. Axiom dependencies

The final verification executed:

```lean
#print axioms Erdos272.exact13
#print axioms Erdos272.exact14
```

The actual output was:

```text
'Erdos272.exact13' depends on axioms:
[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]

'Erdos272.exact14' depends on axioms:
[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

The automated axiom audit reported:

```text
Erdos272.exact13: PASS (Classical.choice, Lean.ofReduceBool, Quot.sound, propext)
Erdos272.exact14: PASS (Classical.choice, Lean.ofReduceBool, Quot.sound, propext)
```

The allowed dependencies were:

| Dependency | Purpose |
| --- | --- |
| `propext` | Propositional extensionality |
| `Classical.choice` | Classical choice |
| `Quot.sound` | Quotient soundness |
| `Lean.ofReduceBool` | Trusted native computation |

Neither final theorem depends on `sorryAx` or
an unproved custom mathematical axiom.

The dependency on `Lean.ofReduceBool` arises from
Lean 4.19.0's `native_decide` mechanism used for
finite computational checks.

Accordingly, the verification relies on Lean's
native-computation trust mechanism in addition
to the standard logical axioms. It is not a
kernel-only verification.

The certificate generator is not a trusted
dependency of either exact-value theorem.

## 8. Reproduction

### 8.1. Select the checkout

```bash
git clone https://github.com/notesbyjoshua/Lean-Proofs.git
cd Lean-Proofs
cd "Erdos 272"
```

The repository pins Lean and Mathlib to version
4.19.0 through its toolchain and dependency files.
The original mask-proof workflow passed at commit
`99e1d820c53e4f6a0b06f771bfd190a5b740d0c0`. The set-theoretic
modules were added at commit `9331d0c`.

### 8.2. Prepare dependencies

With Lean and Lake installed, run:

```bash
lake exe cache get
```

### 8.3. Verify mathematical modules

The mathematical modules can be checked separately:

```bash
lake build Optional ErdosReplay.AnchorExample
bash ErdosReplay/build-nine.sh
lake env lean 'Erdos272N=13and14.lean'
```

This verifies the supporting mathematical
formalization independently of the complete
certificate archive.

### 8.4. Verify the complete archive

To compile the certificate archive and the
unconditional exact-value theorems, run:

```bash
bash ErdosReplay/build-exact.sh
```

The full build processes an archive containing
more than 21 million search nodes and may require
substantial computational resources.

### 8.5. Parallel verification

Alternatively, run the GitHub Actions workflow:

`Verify Erdos 272 in parallel`

The workflow:

1. Compiles the mathematical proof modules.
2. Assigns the certificate modules to 12 shards
   according to estimated computational workload.
3. Verifies the assigned certificates in parallel.
4. Uploads the compiled mathematical and certificate
   artifacts.
5. Confirms that all 825 certificate modules are
   present exactly once.
6. Restores the compiled artifacts.
7. Compiles the complete archive and both unconditional
   exact-value theorems.
8. Checks the exact theorem types.
9. Audits their axiom dependencies.
10. Preserves the final proof audit.

The recorded workflow passed on December 4, 2026 (PST), on the mask proof
commit above. The local set-theoretic audit is recorded in section 10.

## 9. Key source files

| File | Purpose |
| --- | --- |
| `Optional/LowerBounds.lean` | Explicit lower-bound witnesses |
| [`Optional/StarBridge.lean`](Optional/StarBridge.lean) | Centered-family upper bounds |
| `Optional/ExpansionMembership.lean` | Counterexamples to unconditional expansion membership |
| `Optional/ExpansionRows.lean` | Five-term and nine-term expansion identities |
| `Optional/RankRows.lean` | Incidence row substitution and classification |
| `Optional/RankSupport.lean` | Support classification and forced membership |
| `Optional/RankReduction.lean` | Signed-incidence kernel and rank reduction |
| `Optional/RankCases.lean` | Structural reduction theorems |
| [`Optional/CoreBits.lean`](Optional/CoreBits.lean) | Bit-level checker semantics |
| [`Optional/CoreContext.lean`](Optional/CoreContext.lean) | Candidate-pool and context correctness |
| [`Optional/CoreContextQuotas.lean`](Optional/CoreContextQuotas.lean) | Static and dynamic quota soundness |
| [`Optional/CoreDispatcher.lean`](Optional/CoreDispatcher.lean) | Local certificate node soundness |
| [`Optional/CoreTraversal.lean`](Optional/CoreTraversal.lean) | Recursive checker soundness |
| [`ErdosReplay/Checker.lean`](ErdosReplay/Checker.lean) | Executable packed certificate checker |
| `ErdosReplay/NineBounds.lean` | Forced-nine configuration bounds |
| `ErdosReplay/CoreBounds.lean` | Verified core archive and four-core bounds |
| `Erdos272N=13and14.lean` | Combined mathematical proof |
| `ErdosReplay/Exact.lean` | Unconditional mask-based exact values |
| [`Optional/SetStatement.lean`](Optional/SetStatement.lean) | AP equivalence, family transfer, and empty-set proof |
| `ErdosReplay/SetExact.lean` | Unconditional set-theoretic exact values |
| `ErdosReplay/build-exact.sh` | Complete verification script |

## 10. Formal statement audit

[`Optional/SetStatement.lean`](Optional/SetStatement.lean) defines `NonemptyAP` by a start,
a positive common difference, and a positive number of terms.
The theorem `isAP_iff_bounded_nonemptyAP` proves equivalence with
the mask enumerator. The numbering map sends bit `i` to
`i + 1`. It preserves intersections and family cardinalities,
so the exact values transfer to families of subsets of
`{1, ..., n}` with nonempty AP intersections between distinct
members.

The theorem `card_le_one_of_empty_mem` shows that any admissible
family containing the empty set has at most one member.
The theorem `setExactValue_iff_nonempty` equates the exact-value
statements with and without the empty set when the maximum
exceeds one. This applies to both 82 and 95.

`ErdosReplay/SetExact.lean` proves `setExact13 : SetExactValue 13 82`
and `setExact14 : SetExactValue 14 95`, together with the
corresponding declarations for families of nonempty sets.
Both files compiled locally on Lean 4.19.0. The build reused
all 825 compiled certificate modules and the exact-value
module from the successful [parallel verification run](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/47466767193).
The archive coverage modules were rebuilt locally from the
restored modules without replaying the certificates.

`#print axioms` reports `propext`, `Classical.choice`, and
`Quot.sound` for the AP equivalence and the generic transfer.
Both exact set-theoretic values, with either convention on
empty sets, additionally depend on `Lean.ofReduceBool`
through the existing finite checks. The local audit printed the following.

```text
'Erdos272.exactValue_iff_setExactValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272.setExact13' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'Erdos272.setExact14' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'Erdos272.setExact13_nonempty' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'Erdos272.setExact14_nonempty' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
```

The local set-theoretic audit used the Lean sources introduced at commit
[`9331d0c`](https://github.com/notesbyjoshua/Lean-Proofs/commit/9331d0c).
From `Erdos 272`, run these commands after building the archive or
restoring its compiled artifacts.

```sh
lake build Optional.SetStatement
lake env lean -o .lake/build/lib/lean/ErdosReplay/Exact.olean ErdosReplay/Exact.lean
lake env lean ErdosReplay/SetExact.lean
```

If `ErdosReplay.Exact` and its transitive imports are already compiled
on the Lean search path, the last command reuses them. When restoring to
an alternate build directory, place the compiled `Optional/SetStatement.olean`
alongside the restored `Optional` modules.

### GitHub Actions follow-up

The final CI job passed on commit `7106cad` on December 5, 2026.
It checked the proof inputs against the earlier successful run,
restored all 825 compiled certificate modules, and rebuilt archive
coverage and the final proof modules. All nine declarations passed
its axiom check, including the four set-theoretic exact-value theorems
and the two `maxArithInterCard` corollaries.
[Workflow run](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/47548414384) · [Committed axiom log](Lean%20audits/N=13and14/final-set-axioms.log)

### Formal Conjectures

`Optional/FormalConjecturesBridge.lean` proves that the two
admissibility predicates agree, then uses the attaining family and the
upper bound to prove `SetExactValue.maxArithInterCard_eq`.
`ErdosReplay/FinalAudit.lean` applies the bridge at 13 and 14.

The Lean 4.19 compatibility module uses the definitions of
`IsArithInterSet`, `maxArithInterCard`, and the two AP predicates from
the pinned Formal Conjectures sources. [Problem definitions](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjectures/ErdosProblems/272.lean) · [AP definitions](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean)
It writes the two finite-set coercions in Lean 4.19 syntax.
The generic bridge uses `propext`, `Classical.choice`, and `Quot.sound`.

For a local check with `ErdosReplay.Exact` and its imports compiled,
run the following from `Erdos 272`.

```sh
lake build Optional.FormalConjecturesBridge
lake env lean -o .lake/build/lib/lean/ErdosReplay/SetExact.olean ErdosReplay/SetExact.lean
lake env lean ErdosReplay/FinalAudit.lean
```

## 11. Publication status

| Milestone | Status |
| --- | --- |
| Lower-bound constructions | Complete |
| Mathematical upper-bound reductions | Complete |
| Computational exclusions | Complete |
| Certificate checker soundness | Complete |
| Certificate archive coverage | Complete |
| Unconditional encoded exact-value theorems | Complete |
| Full parallel Lean verification | Complete |
| Axiom dependency audit | Complete |
| Explicit set-theoretic statement bridge | Complete |
| Permanent release and verification archive | Pending |
| Final literature and originality review | Pending |
| Independent mathematical review | Pending |

The successful verification establishes the exact
values in the formalized representation:

$$
\boxed{t(13)=82,\qquad t(14)=95.}
$$

The result does not establish the $n=15$ case,
classify all extremal families, or resolve the
general conjecture.

## 12. Relation to previous work

The conjectured extremal value is

$$
B(n)=1+\binom{n}{2}
+\left\lfloor\frac{n-1}{4}\right\rfloor.
$$

Szabó established the corresponding general
lower-bound construction.

Yang established the unrestricted exact values
through $n=12$ and the starred-family upper bound
for all $n$.

Albayrak subsequently reported $t(13)=82$ on
December 3, 2026. The present work developed
the $n=13$ result independently of that report.

The contributions of this work are:

- A signed-incidence and rank-based structural reduction.
- A certified computational treatment of the cases
  $n=13$ and $n=14$.
- The exact-value result for $n=14$.
- Lean verification of both encoded exact-value theorems.

No definitive claim of priority for $n=14$ is made
without a final literature and originality check.

## 13. References

- M. Simonovits and V. T. Sós,
  *Intersection properties of subsets of integers*,
  European Journal of Combinatorics 2 (1981), 363–372.

- T. Szabó,
  *Intersection properties of subsets of integers*,
  European Journal of Combinatorics 20 (1999), 429–444.

- Z. Yang,
  *Exact values and exact upper bounds for families
  of integers with arithmetic progression intersections
  (Erdős Problem #272)*,
  [arXiv:2607.23004](https://arxiv.org/abs/2607.23004),
  July 25, 2026.

- A. Albayrak,
  *The value t(13) = 82 in Erdős Problem #272 and
  families with no common element*,
  December 3, 2026,
  [Zenodo record 24780738](https://zenodo.org/records/24780738).
  Bibliographic details and public availability remain
  subject to final verification.

- [Erdős Problem #272](https://www.erdosproblems.com/272).

- [Lean source and certificate archive](https://github.com/notesbyjoshua/Lean-Proofs/tree/main/Erdos%20272).

## 14. AI disclosure

ChatGPT GPT-6.2 and Codex assisted with the development
of mathematical arguments, computational searches,
certificate design and implementation, Lean
formalization, and preparation of the manuscript
and documentation.

The extent of AI assistance should be disclosed in
any submitted research note or publication.

The author is responsible for reviewing the final
mathematical claims, ensuring reproducibility,
verifying attribution, and accurately reporting
the scope and limitations of the formal verification.

The correctness of the encoded exact-value theorems
is supported by the successful Lean verification,
subject to the documented logical and native-computation
trust assumptions.
