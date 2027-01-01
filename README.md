# Watson 想找的反例，还能回答第三道题

> “我试了很久，想让可数仿紧性失效，可每次仿林德勒夫性也跟着失效了。”
>
> —— Stephen Watson，[*Open Problems in Topology*，1990 年，第 53 页](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=57)（中译）

**我们在 ZFC 中构造了一个仿林德勒夫的 Dowker 空间，而且只用一个连续实函数，就能把它的所有点区分开。** 这个空间既是 Watson 第 39 题的反例，也是他第 40 题要找的例子。连续单射让它还回答了另一问，次可度量的 Dowker 空间能否存在。

**Hexagon 英文预印本**　[A Submetrizable Para-Lindelöf Dowker Space](https://hexagonmath.org/2612.09250v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2612.09250v1 · [阅读 PDF（12 页）](https://hexagonmath.org/pdf/2612.09250v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2612.09250v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.09250v1) · [引用信息](CITATION.cff)

[按论文编号查九条 Lean 证明](docs/paper.md) · [读中文讲义（6 页）](docs/dowker.zh.pdf) · [下载中文演示（14 页）](https://raw.githubusercontent.com/CARL-JOSEPH-LEE/dowker-spaces/main/docs/seminar.zh.pptx) · [看详细构造（英文）](docs/construction.md) · [查原题和公开证明](docs/sources.md)

## 492 和 502 是哪本书里的题？

这两个编号出自 Elliott Pearl 主编的《Open Problems in Topology II》（Elsevier，2007）。Paul J. Szeptycki 在第 27 章 [*Small Dowker spaces*](https://doi.org/10.1016/B978-044452208-5/50027-2) 收录了这两问。Watson 的编号则来自 [1990 年版第 4 章](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=56)。

| 原题 | 问题 | 同一空间给出的答案 |
|---|---|---|
| [Watson 39，1990 年第 52 页](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=56) | 正则 $T_1$ 仿林德勒夫空间一定可数仿紧吗？ | [否，这个反例甚至正规。](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9b8931ebf112335763e2d93d6c5c29e75d649d73/lean/Conjectures/BookProblems/Watson39.lean#L269) |
| [502，章内第 16 题，第 237 页](https://topologybyexample.com/problems/tbe-op-0379.html) | 能否构造仿林德勒夫的 Dowker 空间？即 Tall 和 Watson 的问题，也是 Watson 40。 | [能。它的存在直接否定了上一问。](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fb6303173c51ae12dd32bf9784e384e1c661234/lean/Conjectures/BookProblems/BookProblem502.lean#L1558) |
| [492，章内第 6 题，第 235 页](https://topologybyexample.com/problems/tbe-op-0556.html) | 能否构造次可度量的 Dowker 空间？ | [能。连续单射给出一个较粗的可度量拓扑。](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4d542efbda4f57df7681d944f3b4efb3dca2df83/lean/Conjectures/BookProblems/BookProblem492.lean#L867) |

## 从“附近可数”到“附近有限”，差了多远？

把一个空间用开集盖住，允许用更小的开集重新覆盖它，每个新开集都要落在某个原开集里。拓扑学家称这为**开加细**。

假设无论给什么开覆盖，总能重新盖一次，让每个点都有一个邻域，至多碰到可数个新开集。如果一开始就只给可数个开集，能不能再进一步，让每个点附近只碰到有限个新开集？

我们的空间做不到。另一个看出它有多特别的办法是做乘积。这个空间本身正规，意味着任意两个不交闭集都能用不交开邻域分开。**只要给它添一条闭区间作为第二个坐标，这种分离就可能失败。** 甚至把闭区间换成一个收敛序列连同它的极限点也一样。

[![分层构造示意，点击阅读中文讲义](docs/cover.jpg)](docs/dowker.zh.pdf)

## 联合构造难在哪里？

[联合定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/18accb1974d4b4b628fffc6ccec0c75bedcc9de1/lean/Conjectures/BookProblems/RealParaDowker.lean#L1944)给出基数为 $2^{\aleph_0}$ 的正规 $T_1$ 空间 $X$，它有连续单射 $X\to\mathbb R$，每个开覆盖都有局部可数的开加细，而 $X\times[0,1]$ 不正规。[乘积推论](Dowker.lean)还允许将闭区间换成任何含有可数非闭子集的 $T_1$ 空间。

分别给两道存在题各找一个例子，还不能保证两种性质在同一个空间里相容。沿用 [Balogh 的分层构造](https://doi.org/10.1090/S0002-9939-96-03610-6)时，需要让不同层彼此足够接近，才能破坏乘积的正规性。可一旦给不同的点赋予不同的实数标签，连续性又会限制哪些层间联系能够保留。一个位置可用的覆盖索引表，换个位置可能就失效了。

关键在于让索引表**随位置改变，但在每个点附近保持不变**。纤维 $A$ 只含无理数标签。对有理数 $r<s$，有

$$
A\cap(r,s)=A\cap[r,s].
$$

因此这块区域在纤维中既开又闭，切换索引表就不会在边界上出错。再统一控制各层舍去的例外集，就能留下所有层共用的正测度支撑，保住所需的层间联系。

沿着证明读下去，可以依次查看[索引表切换](Conjectures/BookProblems/RealParaDowker.lean#L287)、[共同支撑](Conjectures/BookProblems/RealParaDowker.lean#L1253)、[闭尾集论证](Conjectures/BookProblems/RealParaDowker.lean#L1490)和[开加细](Conjectures/BookProblems/RealParaDowker.lean#L1890)。

## 如何核对联合定理

英文稿 *A Submetrizable Para-Lindelöf Dowker Space* 的[定理 1.1](Paper.lean#L101)给出同一个空间的全部性质。仓库保留了两种证明不可数仿紧性的方式。

| 证明 | 关键一步 | Lean 入口 |
|---|---|---|
| 论文的开覆盖证明 | 闭尾集的任意开扩张在第零层有公共点，因而初始层覆盖没有点有限的开加细 | [`Dowker.Paper.joint`](Paper.lean#L101) |
| 原始乘积证明 | 与闭区间的乘积不正规，由乘积判据排除可数仿紧性 | [`Dowker.one_space`](Dowker.lean#L12) |

[论文与 Lean 对照表](docs/paper.md)按页码列出主定理、六条引理和两条命题，并解释三个定义。可直接查看[引理 2.1 中闭集的包含关系](Paper/Local.lean#L40)、[有限递归与策略的等价性](Paper/Feasibility.lean#L107)和[公共支撑集的测度下界](Paper/Support.lean#L23)。

## Goldbach 原始证明与独立补充

下表链接到各自 PR 中首次引入该证明的提交，时间为 Git 的提交时间（UTC）。每个文件都与独立仓库中的编译副本逐字节一致。合并记录和原始题页见[来源索引](docs/sources.md)。

| 结果 | Goldbach 原始 Lean | UTC |
|---|---|---|
| 第 492 题 | [BookProblem492](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4d542efbda4f57df7681d944f3b4efb3dca2df83/lean/Conjectures/BookProblems/BookProblem492.lean#L867) | 2026-12-26 19:37:06 |
| 第 502 题 / Watson 40 | [BookProblem502](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fb6303173c51ae12dd32bf9784e384e1c661234/lean/Conjectures/BookProblems/BookProblem502.lean#L1558) | 2026-12-26 19:58:56 |
| 联合定理 | [RealParaDowker](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/18accb1974d4b4b628fffc6ccec0c75bedcc9de1/lean/Conjectures/BookProblems/RealParaDowker.lean#L1944) | 2026-12-26 21:00:13 |
| Watson 39 | [Watson39](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9b8931ebf112335763e2d93d6c5c29e75d649d73/lean/Conjectures/BookProblems/Watson39.lean#L269) | 2026-12-27 00:54:04 |

[补充证明](Supplement.lean)给出了闭尾集论证的两个后果。令 $F_n$ 为高度至少为 $n$ 的点组成的闭集。

- **公共紧集**。对任意一列开集 $G_n\supseteq F_n$，可以选定一列纤维和一个正测度紧集 $K\subseteq[0,3]$。这列纤维中，无论高度如何，只要点的标记在 $K$ 中，它就属于全部 $G_n$。每层都有这样的点。
- **点有限加细也不存在**。对递增覆盖 $X\setminus F_n$ 的任意开加细，总有一点属于无穷多个加细集。这比排除局部有限加细更直接地说明该覆盖在哪一步失效。

## 想和同行讨论的下一步

[Balogh 第 6(1) 题](https://topologybyexample.com/problems/tbe-op-0539.html)进一步要求集合族正规性。给定任意离散闭集族，仿林德勒夫性已经能给每个闭集配一个开邻域，使这些邻域构成[局部可数的族](Expansion.lean)。但不同邻域仍可能重叠。

**能否把这些开邻域选得两两不交，同时保住闭尾集的任意开扩张必有公共点这一性质？** 这一步尚未证明。欢迎熟悉集合论拓扑的同行一起判断，分层构造中的分离条件能否加强到这个程度。

## 在本地复核

安装 [elan](https://github.com/leanprover/elan) 后运行以下命令。项目锁定 Lean 4.36.0 和 Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，无需 Goldbach 账号。

~~~sh
git clone https://github.com/CARL-JOSEPH-LEE/dowker-spaces.git
cd dowker-spaces
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Audit.lean
~~~

`lake build` 默认编译 `Dowker` 和 `Paper` 两个入口。[Audit.lean](Audit.lean) 列出 36 个声明的公理依赖，均仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。四个存档模块保留了原文件头和原有导入方式，Lean 可能提示添加模块头。

## 文献、署名与验证范围

预印本由 Zhongshu Li 署名，2026 年 12 月 27 日在 Hexagon 公开，采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。仓库代码采用 [Apache 2.0](LICENSE) 许可。引用 Lean 证明时请注明所用的提交哈希。

- 乘积判据见 [Dowker（1951）](https://doi.org/10.4153/CJM-1951-026-2) 和 [Atsuji 关于乘积的论文](https://dml.cz/manakin/handle/10338.dmlcz/700626)。
- 形式化题面及参考构造见 [Formal Conjectures 第 27 章](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter27.lean)、[Topology by Example 的 BaloghLayers](https://topologybyexample.com/lean/Spaces/BaloghLayers.html)、[NOTICE](NOTICE) 及各 Lean 文件头。
- DJ Carl（@CARL-JOSEPH-LEE），Codex 参与研究、形式化与写作。四份证明已合并至 [Goldbach Proofs](docs/sources.md)。论文对照、开覆盖证明和其他独立补充均在本仓库中维护。Lean 核验的是所陈述的命题。本文不主张文献首创权，也未经过期刊同行评审。
- [中文讲义源文件](docs/dowker.zh.tex) 使用 XeLaTeX、宋体、黑体和微软雅黑。[中文演示](docs/seminar.zh.pptx) 含讲者备注与来源，封面为分层构造意象图。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/dowker-spaces/tree/af2b9a5cd4662a83b3498bf760f55e043bd08c37)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
