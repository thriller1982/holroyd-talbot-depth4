# Build and verification results / 清洁验收

**Windows x86-64, 2026-12-08.** Lean 4.14.0 (commit `410fab728470`), PowerShell 7, Init-only. `verify.ps1` created an empty build directory, compiled all 19 Lean files in dependency order and removed the temporary outputs. All runs used `--trust=0 -j1 -M256`. The process was limited by a single-process Windows Job Object. The run started with 1,019 MiB physical memory available, reported a peak module working set of 109 MiB, and ended in 20.6 s with exit code 0.

- **26 axiom reports:** only `propext`, `Classical.choice`, and `Quot.sound`. The source and dependency scan found no disallowed declarations, proof shortcuts, or external imports.
- **Positive Lean controls:** $(m,r)=(1,1),(5,3),(6,3)$. Negative control $(4,3)$ rejects the false rank proof.
- **Independent raw-graph check:** five minimum-maximal ranks, 56,432 exact completion fibres, eight exact maximum-intersecting-family checks and 120 compression controls. Paired-circle verification: 86 indexed-template clique checks and 4,070 mixed-start comparisons.
- **Genuine out-of-range fixture:** $(m,r)=(3,6)$, 27 distinct independent sets form a pairwise intersecting family, while the fixed leaf star has size 25. This only tests the guard; it does not claim that every rank above the bound fails.

The clean build and enumeration are independent of TeX, GitHub, and Palomar. Successful compilation certifies the Lean propositions as stated, not literature priority.

