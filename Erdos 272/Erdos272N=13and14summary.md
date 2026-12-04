
# Erdős Problem #272: N = 13 and N = 14

## Problem and Targets

Let $t(N)$ denote the maximum cardinality of a family $\mathcal F$ of distinct subsets of $[N]$ such that the intersection of any two distinct members is a nonempty arithmetic progression (AP).

The conjectured value is

$$
t(N)=1+\binom N2+\left\lfloor\frac{N-1}{4}\right\rfloor.
$$

The two exact-value targets are

$$
\boxed{t(13)=82,\qquad t(14)=95.}
$$

The lower-bound witnesses have been independently checked. The certificate archive contains the finite exclusions used in the proposed upper bounds. Lean verifies the centered-family upper bounds, and the unrestricted exact-value proofs remain conditional.

## Proof Overview

The proof uses signed incidence matrices to reduce Erdős Problem #272 to a linear algebra problem.

Let $a_j(S)$ denote the number of $j$-term arithmetic progressions contained in $S$. Define the Möbius-coefficient kernel

$$
g_N(S)=1-|S|+\sum_{j=2}^{N}\mu(j-1)a_j(S),
$$

where $\mu$ is the Möbius function.

For $N=13,14$, the proposed finite kernel checks test that $g_N(S)$ is nonnegative for every nonempty subset $S\subseteq[N]$ and vanishes precisely when $S$ is an arithmetic progression.

Separating the positive and negative terms into incidence matrices $P$ and $Q$ gives

$$
(PP^\top-QQ^\top)_{A,B}=g_N(A\cap B).
$$

For an admissible family, this matrix is diagonal and positive semidefinite. Consequently, for any $v\in\ker(P^\top)$,

$$
\sum_{A\in\mathcal F}g_N(A)v_A^2
=-\|Q^\top v\|^2.
$$

Since both sides must vanish, every such linear dependence is supported entirely on arithmetic progression members of $\mathcal F$.

The proposed rank reduction uses rank-nullity and row-expansion identities for five- and nine-term APs to put an oversized maximal nonstarred family into one of three configurations.

1. Two eligible five-term AP configurations.
2. A forced nine-term AP configuration.
3. At least four distinct covered seven-term APs.

Families with a common element are handled separately through centered-family upper bounds.

## Computational Exclusions

Each remaining configuration is represented as a clique problem in a compatibility graph, where vertices correspond to subsets of $[N]$ and edges represent nonempty AP intersections.

The exhaustive searches use:

- Reflection symmetry.
- Independent graph-coloring bounds.
- Maximality and nonstarredness constraints.
- Centered-family capacity bounds.
- Dynamic pruning based on covered arithmetic progressions.
- Exhaustive membership-pattern branching.

In particular, for a center $m$, the centered upper bound is

$$
B_m(N)=1+\binom N2+
\left\lfloor\frac{\min(m-1,N-m)}2\right\rfloor.
$$

If $\mathcal D_m$ consists of guaranteed compatible APs containing $m$, then

$$
|\{A\in\mathcal F\setminus\mathcal D:m\in A\}|
\le B_m(N)-|\mathcal D_m|.
$$

This inequality provides additional pruning constraints that strengthen ordinary graph-coloring bounds.

The archive records exclusions for every configuration in the proposed $N=13,14$ reduction. The final difficult configurations for $N=14$, corresponding to masks 15, 30, and 60, were resolved by exhaustive membership-pattern splitting.

## Verification Statistics

| Component | N = 13 | N = 14 | Total |
|---|---:|---:|---:|
| Core certificate trees | 91 | 706 | 797 |
| Exceptional and nine-term certificates | 12 | 16 | 28 |
| Total certificate trees | 103 | 722 | 825 |
| Exact-core reflection classes | 91/91 | 437/437 | 528/528 |
| Starred-family partitions | 13 | 14 | 27 |
| Search nodes | 936,436 | 20,207,383 | 21,143,819 |
| Unresolved computational configurations | 0 | 0 | 0 |

The exclusion certificates were replayed using independent C++ verifiers and subsequently incorporated into an executable Lean certificate checker.

## Lean Verification

The Lean project contains all 825 certificate trees, together with executable verification routines that reconstruct candidate pools, check graph colorings, enforce pruning constraints, and replay exhaustive search branches.

Each certificate acceptance declaration uses `native_decide`. A soundness proof must then connect the checker’s Boolean result to the bound on families.

The project targets Lean 4.19.0 and Mathlib 4.19.0.

Relevant files include:

- `Erdos272N=13and14.lean`: mathematical formalization.
- `ErdosReplay/Checker.lean`: executable certificate checker.
- `ErdosReplay/Cases/`: all 825 certificate modules.
- `ErdosReplay/Coverage.lean`: configuration coverage checks.
- `ErdosReplay/Finite.lean`: finite enumeration checks.
- `ErdosReplay/StarData.lean`: starred-family coloring certificates.
- `Optional/StarBridge.lean`: proved starred-family bounds using the 27 checked partitions.
- `Optional/AnchorRules.lean` and `Optional/AnchorReplay.lean`: sound anchor rules and packed-tree rechecking.
- `Optional/SignedIncidence.lean` and `Optional/CoreRules.lean`: supporting algebra and core-case lemmas.

The independent mathematics CI job builds the proof modules with `lake build Optional`. The replay status and axiom inspections are recorded in [FORMALIZATION_PROGRESS.md](FORMALIZATION_PROGRESS.md).

## Remaining Formalization

The `star` bounds are proved. The remaining work includes closing the forced-nine cases, instantiating the signed-incidence reduction and proving the soundness and coverage of the four-core exclusions. The combined exact-value theorems still require `UpperObligations`.

The general conjecture remains open. Extending the approach to arbitrary $N$ requires controlling the rank contributions of longer arithmetic progressions without exceeding the conjectured upper bound.

## References

- [Erdős Problem #272](https://www.erdosproblems.com/272)
- [Yang's preprint, arXiv:2607.23004](https://arxiv.org/abs/2607.23004)
- [Lean verification repository](https://github.com/notesbyjoshua/Lean-Proofs)

## AI Disclosure

ChatGPT GPT-6.2 was used to help develop mathematical arguments, design and implement computational searches, generate verification certificates, develop Lean formalizations, and prepare the manuscript and documentation.
