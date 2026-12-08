# 文献审计 / Literature audit

**检索日期：** 2026-12-08。**目标：** $S_m$ 由 $m\ge1$ 条四边臂共用一个中心而成。检查是否有公开可复核的证明或 Lean 4 形式化，覆盖每个 $m$ 的整个 $1\le r\le\lfloor(m+1)/2\rfloor$，且将任意相交独立 $r$ 元集族的规模与星族比较。

**查新结论：** 在下述可达正文、预印本和仓库索引中，未找到覆盖上述整体目标的公开证明或重复形式化。配对端点层的 EKR 上界已有先行定理，不能作为新定理；可检验的具体工作是针对四边臂的压缩、两类投影的完成计数与同一固定叶星的分层比较。本审计不是全球优先权证明。

## 与先行工作的逐项边界

| 原始来源 | 已包含的内容与本项目边界 |
| --- | --- |
| [Holroyd–Talbot (2005)](https://doi.org/10.1016/j.disc.2004.08.028)，[作者预印本](https://arxiv.org/abs/math/0307073) | 定义 $\mu(G)$ 为最小极大独立集大小，非严格断言为 $2r\le\mu(G)$，严格极值结构另作猜想。路径与通用低秩已有覆盖；本图的 $\mu(S_m)=m+1$，此处只给非严格断言，不分类所有等号情形。 |
| [Feghali–Johnson–Thomas (2018)](https://arxiv.org/abs/1506.07741) | 对深度 2 的均匀爪给出严格 EKR，另处理中心邻接至少一叶的细长爪。这里每条臂均为四边，非退化实例没有中心相邻叶。 |
| [Feghali–Hurlbert–Kamat (2020)](https://doi.org/10.1016/j.disc.2020.112121) | 对 $nP_3$（三顶点路径的无交并）在 $r\le n/2$ 得到 EKR。$S_m-o=mP_4$，且仍须处理含中心部分。配对与圆排列的思想与本项目相关。 |
| [Hurlbert–Kamat (2022)](https://doi.org/10.1016/j.dam.2022.06.028)，[作者预印本](https://arxiv.org/abs/1610.08153) | 对蜘蛛树所有可行秩确定最大顶点星的位置。等长臂使叶子互换，因此每个叶子均最大，这是在星与星之间比较。本文不把这部分当作新的结论。 |
| [Frankl–Hurlbert (2024), 定理 7](https://glennhurlbert.github.io/Papers/HTCSGpub.pdf#page=3)，[期刊](https://doi.org/10.1016/j.disc.2023.113742) | 对 $n$ 顶点蜘蛛的充分秩界是 $r\le\sqrt{n\ln2}-(\ln2)/2$。这里 $n=4m+1$；例如 $(m,r)=(9,5)$ 已落在本项目范围而不满足该显式界。采用论文原式。 |
| [Fuentes–Kamat (2024 预印本；2025 期刊), 定理 2](https://arxiv.org/html/2407.12289#S2)，[期刊](https://doi.org/10.1016/j.disc.2025.114460) | 匹配子图的混合层（整对与单点对数都为正）已有 EKR 证明，要求 $m\ge2(d+s)$，已包含本文的 $m\ge2(2d+s)-1$；纯层也已有经典结果。 |
| [Nagy (2024 预印本；2025 期刊), 定理 4](https://arxiv.org/html/2407.17455#S2)，[期刊](https://doi.org/10.1016/j.disc.2025.114560) | 恰为本文所需的配对端点层结论，且覆盖更强的 $m\ge 2d+s$，包括纯层。Nagy 也使用圆排列与双计数。本文为自含性保留所需较窄版本的证明，不主张该结论或循环方法的新颖性。先行定理没有给出蜘蛛树压缩、投影回填和中心拆分。 |
| [Hurlbert, arXiv:2501.16144v4, §6, Question 1(d)](https://arxiv.org/html/2501.16144v4#S6)，[综述刊本](https://doi.org/10.1007/978-3-032-18810-6_10) | v4 于 2026-08-22 修订。1(d) 询问一般蜘蛛是否 $r$-EKR，以及均匀蜘蛛与相应路径无交并的 EKR 是否等价。本结果只处理第一个问题的臂长 4 情形，既非任意蜘蛛结论，也未证明第二个等价性问题。 |
| [thriller1982, holroyd-talbot-depth3](https://github.com/thriller1982/holroyd-talbot-depth3)，[Zenodo 10.5281/zenodo.24973987](https://doi.org/10.5281/zenodo.24973987) | 前置项目覆盖臂长 3。此处复用有限计数和配对圆排列的 MIT 形式化基础；在真实图上另建立深度 4 的状态、中心替换与区分 $\{b_i,\ell_i\}$ 和 $\{a_i,\ell_i\}$ 的双投影。深度 3 与深度 4 互不替代；不推断其他臂长。 |

同时核对了 [Gunderson–Meagher–Morris–Pantangi（2025）](https://arxiv.org/abs/2511.18785) 的不交团与深度 2 结果，[Kupavskii](https://arxiv.org/html/2311.02246) 的一般遗传族稀疏秩上界，[Iľkovič–Yan（2026）](https://arxiv.org/abs/2601.16953) 的完美树独立集分布，以及 [Zhang–Tu（2026）](https://arxiv.org/abs/2609.04694) 的蜘蛛独立多项式。它们不包含目标图族在整个临界秩范围内的相交族定理。

## 检索覆盖

- **arXiv 与出版者：** 使用 `Holroyd Talbot spider`、`4-uniform spider`、`depth-four claw`、`length four`、`intersecting independent sets`、`r-EKR` 与作者组合；核对 2024–2026 近邻结果、综述的引用线索及 2026 年 8 月 v4 之后的检索结果。以原论文的图类、秩域和结论为判据。
- **OpenAlex、zbMATH Open、Google Scholar：** OpenAlex API 的 `Holroyd-Talbot spider` 和 `Holroyd Talbot uniform spiders` 分别返回 18 与 5 条，相关条目主要是综述、稀疏图、蜘蛛树叶星及遗传族上界。zbMATH Open API（`Holroyd Talbot spider`）返回了相关条目，包括 Hurlbert–Kamat（Zbl 1497.05254），部分综述字段受授权限制。Google Scholar 公共直查未提取出可核对的结果条目；亦使用域名限定的公开索引。只把可回查至原文的命中作为证据，不声称穷尽引用图。
- **GitHub 与 Zenodo：** 查询 `holroyd-talbot-depth4`、`Holroyd-Talbot spider Lean`、`graph_holroydTalbot` 与组合词。GitHub 仓库 API 的同名深度四查询返回 0；带 `Lean` 或 `spider` 的精确标题主题查询都只返回前置深度三项目。Palomar 公共目录 API 的 `Holroyd-Talbot` 查询返回 0 条。未公开或未索引的代码不在此结论内。

