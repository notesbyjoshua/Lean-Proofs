# Erdős Problem #272

- [Exact values for $n=13,14$](N13N14/Erdos272N=13and14summary.md) gives the proof of $t(13)=82$ and $t(14)=95$ for readers. The [formalization record](N13N14/FORMALIZATION_PROGRESS.md) documents the verified certificate archive, theorem statements, and axiom audits.
- [The $n=15$ investigation](N15/README.md) holds the Round 15 checkpoint, solver, replayer, and remaining masks.

The `N13N14/` directory holds the finite witnesses, rank and anchor applications, 825 certificate modules, centered partitions, and audit records for the completed cases. The reusable definitions and lemmas live in [`Optional/`](Optional/) and the shared replay code in [`ErdosReplay/`](ErdosReplay/). Some of these modules also contain finite instantiations of otherwise reusable lemmas. The packed checker currently accepts the $n=13,14$ certificate formats. The later spectral rules used for $n=15$ have their own C++ replayer.

## Build locally

Run these commands from `Erdos 272/`. Lake uses the same Lean 4.19.0 and Mathlib 4.19.0 project for the shared modules and the completed cases. The source move preserves the existing Lean module names.

```sh
lake exe cache get
lake build Optional N13N14Math ErdosReplay.AnchorExample
bash N13N14/ErdosReplay/build-nine.sh
lake env lean -R N13N14 'N13N14/Erdos272N=13and14.lean'
```

The full build verifies the packed archive and compiles the mask and set-theoretic exact values.

```sh
bash N13N14/ErdosReplay/build-exact.sh
```

## Set-theoretic statement audit

With `ErdosReplay.Exact` and its imports already compiled on the Lean search path, run the following commands. If you keep the restored artifacts in a separate build root, place the newly built `Optional/SetStatement.olean` alongside its restored `Optional/` modules.

```sh
lake build Optional.SetStatement
lake env lean -R N13N14 N13N14/ErdosReplay/SetExact.lean
```

The complete proof uses `native_decide` for finite computations, which accounts for `Lean.ofReduceBool` in the axiom audit. GPT assisted substantially in the proof and implementation. [Verification record](N13N14/FORMALIZATION_PROGRESS.md)
