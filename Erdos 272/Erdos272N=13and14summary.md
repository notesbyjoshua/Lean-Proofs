# Erdős Problem #272: exact values for n = 13 and n = 14

## Result

Let $t(n)$ be the maximum cardinality of a family $\mathcal F$ of distinct subsets of $[n]=\{1,\ldots,n\}$ such that $A\cap B$ is a nonempty arithmetic progression (AP) for every distinct $A,B\in\mathcal F$. Singletons and pairs are APs. The conjectured extremal value, attained by Szabó's construction, is

$$
B(n)=1+\binom n2+\left\lfloor\frac{n-1}{4}\right\rfloor.
$$

We establish the two exact values by a signed-incidence reduction and certified finite exclusions:

$$
\boxed{t(13)=82,\qquad t(14)=95.}
$$

Yang established the unrestricted cases through $n=12$ and the starred-family bound for all $n$. Albayrak subsequently reported $t(13)=82$ (December 3, 2026), although the value for $n=13$ was derived independently of Albayrak's results. The contributions here are a signed-incidence proof approach, the determination for $n=14$, and formal verification of both finite cases. No claim of priority for $n=14$ is made without a final literature check.

## Lower bounds and centered families

Take all sets of size at most three containing $7$. For each $d=1,2,3$, remove the two triples $\{7-2d,7,7+d\}$ and $\{7-d,7,7+2d\}$, and insert the five-term AP centered at $7$ with step $d$ and its two four-term endpoint deletions. Each replacement adds one set. Distinct small sets intersect in at most two points; the only non-AP triples through $7$ in the new five-term APs are the removed triples. The added APs contain $7$ and have AP intersections. Thus this gives $1+\binom n2+3$ members for both sizes. The explicit witnesses are checked in `Optional/LowerBounds.lean`.

For each possible center $m\in[n]$, define

$$
B_m(n)=1+\binom n2+\left\lfloor\frac{\min(m-1,n-m)}2\right\rfloor.
$$

For each center $m$, the certificate partitions the subsets containing $m$ into at most $B_m(n)$ classes. Two distinct sets in the same class have incompatible intersections, so an admissible family can take at most one set from each class. This handles every family with a common element because $B_m(n)\le B(n)$. Any family larger than $B(n)$ can then be extended to an inclusion-maximal family with no common element. Such a family contains no singleton, since every other member would have to meet it.

## Signed-incidence reduction

For $S\subseteq[n]$, let $a_j(S)$ count its $j$-term AP subsets, and let $\mu$ be the Möbius function. Define

$$
g_n(S)=1-|S|+\sum_{j=2}^n\mu(j-1)a_j(S).
$$

For $n=13,14$, the finite kernel check establishes $g_n(S)\ge0$ on every nonempty subset, with equality exactly for APs. The positive features are the empty set and APs of lengths $2,7,11$; the negative features have lengths $1,3,4,6,8,12,14$ (only lengths at most $n$ occur). The matrices $P,Q$ record containment of these features in members of $\mathcal F$. For an admissible family,

$$
PP^{\mathsf T}-QQ^{\mathsf T}=\operatorname{diag}(g_n(A):A\in\mathcal F).
$$

If $P^{\mathsf T}v=0$, then

$$
\sum_{A\in\mathcal F}g_n(A)v_A^2=-\|Q^{\mathsf T}v\|^2.
$$

Both sides must vanish. Hence a dependence is supported only on AP members and annihilates all signed features.

Call a seven-term AP *covered* if it lies in a family member. With at most three covered seven-term APs, no eleven-term AP can be covered and there are at most $1+\binom n2+3=B(n)$ active positive coordinates. An oversized family therefore yields a nonzero dependence. Under this hypothesis, AP members have length at most nine; the only AP lengths missing from the full feature basis are five and nine.

Write $R(W)$ for the full incidence row of $W$. For a $(2h+1)$-term AP $W$ ($h=2$ or $4$) with endpoints $l,r$ and center $c$, one has

$$
\begin{aligned}
R(W)={}&R(W\setminus\{r\})+R(W\setminus\{l\})-R(W\setminus\{l,r\})\\
&+R(\{l,c,r\})-R(\{l,c\})-R(\{c,r\})+R(\{c\}).
\end{aligned}
$$

Feature-indexed rows form a basis by triangularity. Substitute the displayed identities in the dependence and equate coefficients in this basis, including coordinates for features not in the family. It is **not** assumed that every row on the right belongs to the family. A uniquely contributing nonzero coordinate forces its feature to be a member by cancellation. Maximality also forces membership of a subprogression of a known AP member if it meets every allowable nonempty AP trace inside that member.

The support scan enumerates candidate collections of five- and nine-term APs with nonzero coefficients. At each step it checks that the proposed members can coexist, counts the seven-term APs they already cover, and uses unique contributions and the maximality rule to infer further members. These checks either eliminate the proposed support or force an anchor configuration. Together with the active-coordinate count, this gives three alternatives for an oversized maximal family with no common element.

1. An exceptional configuration: two eligible five-term APs of distinct steps with a common center, together with their four endpoint-center pairs.
2. A forced nine-term configuration. For some $1\le a\le n-8$, the family contains the eight APs with $(\text{start},\text{step},\text{length})$ equal to $(a,1,9)$, $(a,2,5)$, $(a,1,8)$, $(a+1,1,8)$, $(a+1,1,7)$, $(a,2,4)$, $(a+2,2,4)$, and $(a+2,2,3)$.
3. At least four distinct covered seven-term APs.

The first two alternatives are excluded by sound packed anchor certificates. The third is excluded by the core archive.

## Certified computational exclusions

Use the compatibility graph on nonempty subsets of $[n]$, with edges precisely for nonempty AP intersections. A covered core $C$ restricts every candidate $S$ to have $C\cap S$ empty or an AP: intersect $C$ with the intersection of $S$ and a family member covering $C$. An exact core mask also forbids candidates covering any excluded core. For each absent core maximality requires an incompatible witness. For a covered core that is not itself a member, the witness must be disjoint. Membership-pattern splits cover both possibilities.

For any collection $\mathcal D$ of APs guaranteed to meet each family member in an AP or the empty set, put $\mathcal D_m=\{D\in\mathcal D:m\in D\}$. Augment the family members containing $m$ by $\mathcal D_m$. The centered bound then gives

$$
|\{A\in\mathcal F\setminus\mathcal D:m\in A\}|\le B_m(n)-|\mathcal D_m|.
$$

Initially $\mathcal D$ contains the APs of length at most three and the AP subsets of required cores. During replay it can grow to include all AP subsets of selected members. The resulting capacities, maximality witnesses, and independent-color bounds justify pruning and exhaustive branching. At a node with $H$ selected, a proper independent-class partition of the residual pool into $q$ classes bounds every completion by $|H|+q$. Every accepted branch must cover every possible completion and every leaf must rule out a completion of size $B(n)+1$.

There are eight seven-term APs for $n=13$ and ten for $n=14$. Reflection $i\mapsto n+1-i$ reduces the exact covered-core masks with at least four cores to 91 and 437 classes, respectively. A checked header-coverage scan handles exact masks, partial masks and membership subcases. `acceptsCore_sound` turns each successful replay into the corresponding mathematical bound; `archivedFourBound` combines these bounds with the coverage proof. The final theorem combines the starred, rank-reduction, exceptional, nine-term and four-core bounds with the lower witnesses.

## Verification statistics

| Component | n = 13 | n = 14 | Total |
|---|---:|---:|---:|
| Core certificate trees | 91 | 706 | 797 |
| Exceptional and nine-term trees | 12 | 16 | 28 |
| Total packed trees | 103 | 722 | 825 |
| Exact-core reflection classes covered | 91/91 | 437/437 | 528/528 |
| Starred-family partitions | 13 | 14 | 27 |
| Search nodes | 936,436 | 20,207,383 | 21,143,819 |

These are archive counts, not a fresh benchmark. The packed data were compared against the original text certificates; the C++ replays and the Lean checker provide distinct verification layers. The search generator is not a trusted proof dependency. The general packed checker proves the bounds from acceptance, rather than assuming that an external program returned success.

## What Lean verifies

The implementation uses Lean 4.19.0 and Mathlib 4.19.0. Subsets are represented by bounded binary masks; bitwise AND represents intersection. The AP predicate enumerates masks with positive length and positive common difference. The correspondence follows because such progressions encode distinct bits, and every nonempty AP in the ground set occurs in the enumeration (singletons can use difference one). Lean proves this correspondence in `isAP_iff_bounded_nonemptyAP`, using a set-theoretic predicate defined by a start, positive difference, and positive length. The decoding bijection preserves intersections and family cardinality. A family containing the empty set has at most one member, so requiring all members to be nonempty preserves both maxima.

The main declarations and their dependencies are listed in these modules.

| File | Role |
|---|---|
| `Optional/LowerBounds.lean` | Lower-bound witnesses |
| [`Optional/StarBridge.lean`](Optional/StarBridge.lean) | Centered-family bounds |
| `Optional/RankCases.lean` | Rank-reduction theorems |
| `ErdosReplay/NineBounds.lean` | Forced-nine bounds |
| [`ErdosReplay/Checker.lean`](ErdosReplay/Checker.lean) | Executable packed replayer |
| [`Optional/CoreContextQuotas.lean`](Optional/CoreContextQuotas.lean) | Core-checker soundness and coverage application |
| `ErdosReplay/CoreBounds.lean` | Archived four-core bound |
| `ErdosReplay/Exact.lean` | Unconditional mask-based exact values |
| [`Optional/SetStatement.lean`](Optional/SetStatement.lean) | AP equivalence, family transfer, and empty-set proof |
| `ErdosReplay/SetExact.lean` | Unconditional set-theoretic exact values |

The set-theoretic declarations are

```lean
theorem Erdos272.setExact13 : Erdos272.SetExactValue 13 82
theorem Erdos272.setExact14 : Erdos272.SetExactValue 14 95
```

Run the mask-proof verification from `Erdos 272` with the committed dependency manifest. The formalization record gives the additional commands to check the set-theoretic statements.

```sh
lake exe cache get
bash ErdosReplay/build-exact.sh
```

The parallel verification checked all 825 certificate modules. The local set-theoretic audit reused those compiled modules. Lean reported `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool` for both exact values and their versions with nonempty sets. The bridge itself uses only the first three. [Successful parallel run](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/47466767193) · [Verification record](FORMALIZATION_PROGRESS.md) · [Statement audit commands](FORMALIZATION_PROGRESS.md#10-formal-statement-audit)

The follow-up GitHub Actions run checked both set-theoretic values and the corollaries `maxArithInterCard 13 = 82` and `maxArithInterCard 14 = 95` against the pinned Formal Conjectures definitions. The final job reused all 825 compiled certificate modules. [Final CI run](https://github.com/notesbyjoshua/Lean-Proofs/actions/runs/47548414384) · [Axiom log](Lean%20audits/N=13and14/final-set-axioms.log)

## Scope and references

The $n=15$ case is a separate investigation.

- M. Simonovits and V. T. Sós, *Intersection properties of subsets of integers*, European Journal of Combinatorics 2 (1981), 363–372.
- T. Szabó, *Intersection properties of subsets of integers*, European Journal of Combinatorics 20 (1999), 429–444.
- Z. Yang, *Exact values and exact upper bounds for families of integers with arithmetic progression intersections (Erdős Problem #272)*, [arXiv:2607.23004](https://arxiv.org/abs/2607.23004), July 25, 2026.
- A. Albayrak, *The value t(13) = 82 in Erdős Problem #272 and families with no common element*, version 1.0, December 3, 2026, [Zenodo record 24780738](https://zenodo.org/records/24780738).
- [Erdős Problem #272](https://www.erdosproblems.com/272).
- [Lean source and certificate archive](https://github.com/notesbyjoshua/Lean-Proofs/tree/main/Erdos%20272).

## AI disclosure

ChatGPT GPT-6.2 and Codex (ChatGPT GPT-6.2 Sol) assisted with mathematical arguments, computational searches, certificate design and implementation, Lean formalization, and preparation of the manuscript and documentation. The author is responsible for the final mathematical claims, reproducibility, and attribution.
