# The Holroyd–Talbot conjecture for depth-four uniform spiders

**thriller1982** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)

For the tree $S_m$ obtained by identifying the origins of $m\ge1$ paths of length four, the minimum size of a maximal independent set is $m+1$. For every $1\le r\le\lfloor(m+1)/2\rfloor$, every pairwise intersecting family of independent $r$-sets is at most the star at **any fixed leaf**. That star is itself an intersecting family, so the bound is attained.

研究对象为 $m$ 条四边臂共用中心的均匀蜘蛛树。结论覆盖完整的非严格 Holroyd–Talbot 秩区间；每个固定叶星均达到最大相交族大小。没有对任意蜘蛛树、区间外的秩、路径无交并的等价性或全部等号结构作断言。

- [English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [自含证明](PROOF.md)
- [Literature audit / 文献边界](LITERATURE-AUDIT.md) · [Review / 审查](REVIEW.md) · [Build results / 验收](BUILD-RESULTS.md)
- [Version 1.0.0](https://github.com/thriller1982/holroyd-talbot-depth4/releases/tag/v1.0.0) · [Zenodo DOI 10.5281/zenodo.24979257](https://doi.org/10.5281/zenodo.24979257)

## What is proved

The centre-containing and centre-free parts use distinct paired endpoint projections, $\{b_i,\ell_i\}$ and $\{a_i,\ell_i\}$. Compression makes both projected families intersecting. Exact completion counts on each layer compare the two parts to disjoint portions of **the same** leaf star. The paired-seat EKR inequality is due to [Nagy](https://arxiv.org/abs/2407.17455); the mixed layers in this range were already covered by [Fuentes–Kamat](https://arxiv.org/abs/2407.12289). The depth-four argument extends the approach of the [depth-three project](https://doi.org/10.5281/zenodo.24973987) with a different centre move and a two-projection decomposition. The literature audit does not establish worldwide priority.

## Lean statement

```lean
theorem Spider.graph_holroydTalbot {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (F : List (Spider.VertexSet m)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, Spider.IndependentSet A ∧ Spider.vertexCard A = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin m) :
    F.length ≤ (Spider.vertexStar r (.leaf j)).length
```

[Graph.lean](Spider/Graph.lean) encodes and decodes actual sets of vertices, with no restriction other than independence and cardinality. The finite duplicate-free list represents a family without counting multiplicities. [Completion.lean](Spider/Completion.lean) supplies the exact coefficient counts and [Theorem.lean](Spider/Theorem.lean) sums the appropriate fibres.

## Reproduce

On Windows with PowerShell 7, Lean 4.14.0, and Node.js:

```powershell
. $pathToLeanBootstrap
.\verify.ps1 -LeanBootstrap $pathToLeanBootstrap
```

The bootstrap should expose Lean 4.14.0 on PATH. The verification command creates a new build directory for each run, uses single-process `--trust=0 -j1 -M256`, audits the declared axioms, and runs both positive and negative controls and independent raw-graph enumeration. It needs no Mathlib or network access. The optional `-KeepBuild` keeps the otherwise temporary build for inspection. See [SHA256SUMS.txt](SHA256SUMS.txt) for archive verification.

Code: [MIT](LICENSE). Papers and documentation: [CC BY 4.0](LICENSE-DOCS.md).

