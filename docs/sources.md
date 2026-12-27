# 原题出处与公开证明

## 从原书查题

Elliott Pearl 主编的 *Open Problems in Topology II*（Elsevier，2007）第 27 章由 Paul J. Szeptycki 撰写，题为 [Small Dowker spaces](https://doi.org/10.1016/B978-044452208-5/50027-2)。下表的页码按纸书标注。

| 2007 年全书编号 | 章内编号和页码 | 数学问题 | Formal Conjectures 题面 |
|---|---|---|---|
| 492 | [第 6 题，第 235 页](https://topologybyexample.com/problems/tbe-op-0556.html) | 次可度量的 Dowker 空间是否存在？ | [problem_492](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter27.lean#L68-L74) |
| 502 | [第 16 题，第 237 页](https://topologybyexample.com/problems/tbe-op-0379.html) | 仿林德勒夫的 Dowker 空间是否存在？（Tall、Watson） | [problem_502](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter27.lean#L113-L122) |

另一本书 *Open Problems in Topology*（J. van Mill 和 G. M. Reed 主编，1990）第 4 章由 Stephen Watson 撰写。他在[第 52 页](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=56)列出第 39 题（全书第 107 题），在[第 53 页](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=57)列出第 40 题（全书第 108 题）。后者与 2007 年的第 502 题相同。

## 从 Goldbach 核对提交

以下四个 Lean 文件与相应提交中的公开版本逐字节一致。每行第一个链接指向该 PR 内首次加入相应证明的提交，所列为 Git 提交时间，PR 链接指向合并记录。可在仓库根目录运行 `sha256sum -c SHA256SUMS` 核对文件。

* [BookProblem492 原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4d542efbda4f57df7681d944f3b4efb3dca2df83/lean/Conjectures/BookProblems/BookProblem492.lean#L867) · 2026-12-26 19:37:06 UTC · [合并后文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7a2ec2216dee6f3e1b0d0686a219c99d9b5e7a4e/lean/Conjectures/BookProblems/BookProblem492.lean) · [PR 14924](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/14924) · [Goldbach 题页](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-book-problem-492)
* [BookProblem502 原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4fb6303173c51ae12dd32bf9784e384e1c661234/lean/Conjectures/BookProblems/BookProblem502.lean#L1558) · 2026-12-26 19:58:56 UTC · [合并后文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/22c87e8d4dd7bde2d311e0e6772d4273780c3b0f/lean/Conjectures/BookProblems/BookProblem502.lean) · [PR 14931](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/14931) · [Goldbach 题页](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-book-problem-502)
* [RealParaDowker 原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/18accb1974d4b4b628fffc6ccec0c75bedcc9de1/lean/Conjectures/BookProblems/RealParaDowker.lean#L1944) · 2026-12-26 21:00:13 UTC · [合并后文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7a7204268e7b1f46e561cf1190009a04950f5ab1/lean/Conjectures/BookProblems/RealParaDowker.lean) · [PR 14950](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/14950) · [Goldbach 题页](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-real-para-dowker)
* [Watson39 原始证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9b8931ebf112335763e2d93d6c5c29e75d649d73/lean/Conjectures/BookProblems/Watson39.lean#L269) · 2026-12-27 00:54:04 UTC · [合并后文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/12cd7368f0734711c695017f1045292557776cf0/lean/Conjectures/BookProblems/Watson39.lean) · [PR 15021](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15021) · [Goldbach 题页](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-watson-39)

## 独立仓库的推论与补充证明

- [Dowker.one_space](../Dowker.lean) 将 Watson39 的乘积判据用于 RealParaDowker 构造的空间，直接验证三问可以共用同一个空间。
- [Dowker.locallyCountableExpansion](../Expansion.lean) 说明仿林德勒夫性如何给出局部可数的开扩张。它用来解释与 Balogh 第 6(1) 题的距离。
- [BothLayers.compactWitness](../Supplement.lean) 在构造的公共支撑上同时去掉所有层的例外集，利用内正则性选取正测度紧集。
- [BothLayers.commonCompact](../Supplement.lean) 将这一结论应用于构造所得拓扑的闭尾集开扩张。
- [BothLayers.noPointFinite](../Supplement.lean) 证明初始层构成的开覆盖没有点有限的开加细。

## 论文对应的形式化证明

[论文与 Lean 对照表](paper.md)按英文稿的页码和编号给出全部九条正式结论。[Paper.lean](../Paper.lean) 从给定的可数开覆盖直接推出不可数仿紧性。[Paper 目录](../Paper)补充区间逼近、条件扩充、可行性、代表选择、公共支撑与相邻层传递的证明。对原始构造的复用和改写见各文件头及 [NOTICE](../NOTICE)。

以上独立补充均不另计为 Goldbach 提交。中文讲义与演示文稿概述证明，英文构造笔记详述乘积证明。封面采用 AI 生成的分层示意图，光线表示层间传递关系。
