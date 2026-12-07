# Certificates for the induced-path and transversal-star cases

All certificates exclude compressed counterexamples of size $\binom n2+2$. The [proof and audit](Proof.md) explain how the three order-twelve certificates, together with the earlier threshold-seven result, give $t_{\mathrm{ns}}(12)=67$.

| Order | Branch | Roots | Nodes | Raw bytes | Generation | Replay |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 12 | Empty graph, maximum intersection six | 219 | 10,269,195 | 10,922,853 | 153.69 s | 153.13 s |
| 12 | Star with selected edge present | 66 | 921,083 | 954,163 | 19.80 s | 18.73 s |
| 12 | Star with selected edge missing | 66 | 7,704 | 8,012 | 0.31 s | 0.43 s |
| 13 | Star with selected edge present | 78 | 4,210,369 | 4,357,545 | 307.28 s | 238.32 s |
| 13 | Star with selected edge missing | 78 | 48,494 | 49,676 | 4.65 s | 6.19 s |
| 14 | Star with selected edge missing | 91 | 184,798 | 187,554 | 76.97 s | 96.27 s |

## Induced-path roots

The search space is all subsets of size at least three. Two are compatible when their intersection is a nonempty AP with at most six terms. Fix a member $A$ and two distinct 6-APs $U,V\subseteq A$. Include the root only if there can be a distinct member $B$ with $A\cap B=U$ and another $C$ with $A\cap C=V$, such that $B\cap C$ is a nonempty AP with at most five points. Keep one position from each reflection orbit. The replay checks the root list by constructing all 6-APs and distributing exterior points. The two witness sets consist of candidates with at least one mate on the other side having the required short intersection. Each root requires that a member be selected from each witness set. This is a relaxation of the condition on the two witnesses, which makes the exclusion sufficient.

Each root also enforces a short avoider at every point, a member missing every ground pair, compression for each AP subset of $A$, and the endpoint quotas. The two six-point traces through a ground endpoint contribute the one-sided correction even when the neighbour itself has yet to be selected, since every solution must supply it. [Endpoint quota](../EndpointAnchors/Proof.md#an-endpoint-bound-from-a-long-progression)

## Star roots

Choose an ordered hub and leaf $(x,y)$, up to reflection. The hub is incident to every transversal edge. In the present case fix $\{x,y\}$, discard all candidates that miss it, and search for $\binom n2+1$ further members. In the missing case compression forces each member to choose exactly one point from $\{x,y\}$, and the target is $\binom n2+2$ further members. The two cases both permit pair candidates only if they contain $x$. Every pair avoiding $x$ must be missed by some member. Every centre needs a short avoider, and at least one member must contain a 6-AP by the five-term theorem.

At a ground endpoint $c$ the one-sided rooted budget gives $\binom{n-1}{2}+b_c$ as an upper bound for the number of rooted members, where $b_c$ counts actual pairs through $c$. Thus the endpoint avoider quota is at least $n+1-b_c$. For $c\ne x$ use $b_c\le1$. For $c=x$ use $b_c\le n-1-\lfloor(3n+2)/10\rfloor$, since a short avoider must contain all actual leaves. In the present case the fixed pair counts towards every obligation it already satisfies.

## Independent replay

The generator recognizes APs using adjacent gaps. Python reconstructs the compatibility graph from traces by enumerating every progression by start, step and end, and checks all root masks, witness conditions and quotas independently. Then it passes the state and proof stream to the existing [proof kernel](../EndpointAnchors/proof_kernel.cpp). The root-local witness indices are translated to unique indices for the replay, with explicit checks of tag syntax, index ranges and proof lengths. Node tags and their semantics are as in the [endpoint-anchor certificates](../EndpointAnchors/Replay.md#coverage). The kernel checks every branch and consumes exactly the recorded bytes at each root.

Run from the Erdős 272 Lake project. Keep C++ assertions enabled and run Python without optimization.

~~~sh
work=$(mktemp -d)
g++-15 -O3 -std=c++17 -Wall -Wextra Nonstarred/EndpointAnchors/proof_kernel.cpp -o "$work/kernel"
python3 Nonstarred/InducedPaths/replay.py Nonstarred/InducedPaths/N12path "$work/kernel"
python3 Nonstarred/InducedPaths/replay.py Nonstarred/InducedPaths/N12present "$work/kernel" --mode present
python3 Nonstarred/InducedPaths/replay.py Nonstarred/InducedPaths/N12missing "$work/kernel" --mode missing
python3 Nonstarred/InducedPaths/replay.py Nonstarred/InducedPaths/N13present "$work/kernel" --order 13 --mode present
python3 Nonstarred/InducedPaths/replay.py Nonstarred/InducedPaths/N13missing "$work/kernel" --order 13 --mode missing
python3 Nonstarred/InducedPaths/replay.py Nonstarred/InducedPaths/N14missing "$work/kernel" --order 14 --mode missing
~~~

To regenerate, compile [generate.cpp](generate.cpp) with the same flags. Call the executable with the output prefix for the order-twelve path case, or with the order, mode `present` or `missing`, and output prefix for a star case. Compress the emitted `.proof` with `gzip -n`. The order-twelve star streams regenerated byte for byte using the final generator.

The new order-twelve replays use 11,197,982 nodes across the three branches. With the earlier order-twelve threshold-seven certificate the total is 26,018,917 nodes. This gives a workload comparison with the archived 21,143,819 nodes for the unrestricted order-thirteen and order-fourteen certificates, with different search domains. An exploratory order-thirteen empty-graph run, with maximum intersection eight and $[1,7]$ required as a member, reached its 2.5 million node cap before completing the first core case. This run yields no additional exclusion.

| File | SHA-256 |
| --- | --- |
| [generate.cpp](generate.cpp) | `56c833392600a215eb5442abfe18b28e1f02855fa9f428e918d0a830fd25860c` |
| [replay.py](replay.py) | `47e5abcd5de844e52905a366628f06e1b2fa3e033cb5814b5e0c7efea986ca1f` |
| [N12path.roots](N12path.roots) | `a3b9d218afe79fea29e82f4934f576334fabfadb68a86f238f643cc71d2a7d1d` |
| [N12path.proof.gz](N12path.proof.gz) | `e95ca8f2233540b4fdf82bbee4100fcd615e9add517f7ac0412c15039286143f` |
| [N12present.roots](N12present.roots) | `debd7852fe2b90f4b83aa4dae67444b48fc84590671c53a52996250725a87997` |
| [N12present.proof.gz](N12present.proof.gz) | `b84f450b6579931517d751c65b257e3bca36d7d9ebdadfdd2fb08a7e0528e708` |
| [N12missing.roots](N12missing.roots) | `2a9d38152b37159df30f9a68e06e79e0c51ecd9fda03ed1b8532ac1d5669046c` |
| [N12missing.proof.gz](N12missing.proof.gz) | `6de22bf6776c6df5030bda6b9e176c95b3514b55549efb06a5efbe18dae4242d` |
| [N13present.roots](N13present.roots) | `a2790c84098c6adb19e9f3caee3e31bb96e98b8c3e947c546998534d3ba5edee` |
| [N13present.proof.gz](N13present.proof.gz) | `8b7f203a42add9886cb8e9287ba1f446ef91db21ec01aa794a3b3b96f757634e` |
| [N13missing.roots](N13missing.roots) | `b790478017d8ea87c71c2a4ba7d2975eb84db034a95544a055b685e275e0f8fc` |
| [N13missing.proof.gz](N13missing.proof.gz) | `c991580d75a3f2bb06bc5364d009089e2f716cc5ebff39b469b509d8dfe1697d` |
| [N14missing.roots](N14missing.roots) | `0259802b12e8a9d009f9fe24d61c8564e44446c4be836ababa8ae9de5645f8b8` |
| [N14missing.proof.gz](N14missing.proof.gz) | `665a13ab23b93a0e86dc655a4992e7a0721880ac5688a0a21fd285f6f3f7879a` |

## Lean

~~~sh
lake env lean Nonstarred/InducedPaths/CountingCore.lean
work=$(mktemp -d)
mkdir -p "$work/Nonstarred"
lake env lean -o "$work/Nonstarred/PrivateTriple.olean" Nonstarred/PrivateTriple.lean
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean Nonstarred/InducedPaths/Gap.lean' _ "$work"
~~~

[CountingCore.lean](CountingCore.lean) checks the clique relation and block support, the residue-count inequality, and the rational numerical checks at the base of the tail. [Gap.lean](Gap.lean) checks that a hull contained in a member and containing a consecutive gap must have exactly the step of that gap. The proofs use only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The full incidence and stability proofs, and the search certificates, are outside Lean.
