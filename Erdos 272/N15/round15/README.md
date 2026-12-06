# Erdos 272, n=15: Round 15 (five- and six-core configurations)

Continues the 532 unresolved exact masks in Round 14. Uses the unchanged mode-22 spectral generator and separate C++ replayer. Earlier exclusions, rank/anchor arguments and checker soundness are inherited, not independently re-proved in this round. This is a research supplement, not a complete proof or Lean formalization.

## Results

23 distinct five-/six-core masks attempted in 24 runs. 21 complete exclusion certificates passed replay, totaling 337,754 nodes. Mask 3139 timed out initially and closed on retry. Masks 1167 and 1223 remain unresolved. Twelve five-core and nine six-core cases were excluded. The pool sizes were computed from the original exact-mask constraints; batches 1-5 used the smallest raw pools among masks not listed in Round 13/14's attempted middle-core batches; batch 6 retried 3139 and tested three more fresh masks. Node caps were 90,000 in batches 1-2, 100,000 in batch 3, 120,000 in batches 4-5, and 150,000 in batch 6; per-case time limits were 12, 13, 14, 15, 15, and 19 seconds respectively. No new pruning rule was introduced.

Remaining by core count: 4:99, 5:198, 6:122, 7:72, 8:15, 9:5. Cumulative coverage is 1442/1953, approximately 73.84%; 511 unresolved. There are 320 remaining five-/six-core masks. Coverage is conditional on the earlier proof obligations and soundness of the replayer.

## Reproduction

```sh
g++ -O3 -std=c++17 -march=native verifier.laplacian.cpp -o ver22
for i in 1 2 3 4 5 6; do
  ./ver22 batch$i/*.txt > batch${i}_replay.log
done
python audit.py
```

Compile `generator.laplacian.cpp` similarly to obtain `gen22`; `python run.py ./gen22 output 150000 19 input.json` launches a new batch. The generator and verifier hashes match Round 14. The input lists, logs, certificates, audit script and exact remaining-mask list are included. No repository edits were made.
