# 从论文编号查 Lean 证明

[A Submetrizable Para-Lindelöf Dowker Space](https://hexagonmath.org/2612.09250v1) 的核心是同一个空间 $X$。它同时具有仿林德勒夫性和一个到实数轴的连续单射，却有一个可数开覆盖连点有限的开加细都没有。这给出第 492 题和第 502 题所求的例子，并否定 Watson 第 39 题。Watson 第 40 题与第 502 题是同一问。[原书页码与各题出处](sources.md)

**读主结论**可以直接看 [第 1 节的联合定理](../Paper.lean#L101)。**读证明**建议先看 [第 4 节的第零层公共点](../Paper/Transfer.lean#L183)，再回到 [第 2 节的开覆盖](../Paper.lean#L79)。这样能先看出为何需要跨越所有高度的共同支撑。

## 九条正式结论

页码对应 [Hexagon 英文预印本第 1 版](https://hexagonmath.org/pdf/2612.09250v1)，共 12 页。点击声明名可直接定位源码。新增声明在 `Dowker.Paper` 命名空间，复用的三个原始声明在 `BothLayers` 下。

| 页 | 论文编号 | 结论及需核对的条件 | Lean 声明 |
|---:|---|---|---|
| 2 | 定理 1.1 | 正规 $T_1$、连续统基数、仿林德勒夫、不可数仿紧、连续单射入 $\mathbb R$ 全部作用于同一个 $X$ | [`joint`](../Paper.lean#L101) |
| 3 | 引理 2.1 | $U$ 开，$F$ 闭，$U\subseteq F\subseteq V$，$F\setminus U\subseteq\mathbb Q$，损失至多 $2^{-m}$ | [`clopenApproximation`](../Paper/Local.lean#L40) |
| 4 | 引理 2.2 | 同一列同时实现可数多个标签的指定数据 | [`coding`](../Conjectures/BookProblems/RealParaDowker.lean#L42) |
| 5 | 命题 2.4 | 任意开覆盖都有局部可数的开加细 | [`Geometry.refinement`](../Conjectures/BookProblems/RealParaDowker.lean#L1890) |
| 6 | 命题 2.5 | 任意两个不交闭集都有不交的开邻域 | [`Geometry.normalLayers`](../Conjectures/BookProblems/RealParaDowker.lean#L1750) |
| 7 | 引理 3.2 | 给定原来的一对 $B,g$，用 $B\cap C$ 缩小邻域，用 `g.join h` 扩充原条件，并保留传递性质 | [`prepareExtension`](../Paper/Local.lean#L110) |
| 9 | 引理 3.4 | 满足式 (10) 的一列足以推出整个要求可行 | [`reflection`](../Paper/Selection.lean#L73) |
| 9 | 引理 3.5 | 同时选出全部代表，保证额外标签互不相交且避开 $M_T$，并满足式 (11) 的两项要求 | [`simultaneousSelection`](../Paper/Selection.lean#L127) |
| 10 | 引理 4.1 | 由前面各标签的式 (12) 得到相邻层传递式 (13)。普通阶段还保证 $x_a\in L_j$ | [`transfer`](../Paper/Transfer.lean#L111) |

## 记号如何对应

- **定义 2.3**　四组有限数据合在 [`Cmd`](../Conjectures/BookProblems/RealParaDowker.lean#L183) 中。`tr.sign`、`tr.mask` 分别存有符号和无符号的测试，`tags`、`ask` 存标签及要保留的指标。[`pass`](../Conjectures/BookProblems/RealParaDowker.lean#L199) 对应式 (4)，[`triggers`](../Conjectures/BookProblems/RealParaDowker.lean#L213) 将符合条件的下一层点送入目标截面。
- **定义 3.1**　[`guardAt`](../Conjectures/BookProblems/RealParaDowker.lean#L427) 给出单个标签所需的局部常值和传递条件。[`safe`](../Conjectures/BookProblems/RealParaDowker.lean#L440) 的额外标签集取空时就得到准备好的条件。
- **定义 3.3**　[`Feasible`](../Paper/Feasibility.lean#L23) 按 $H$ 的大小递归。空集时使用式 (8)，否则在最小标签处先选有限集对 $(E,J)$，再对每个可数 $L$ 进入[式 (9) 的后继要求](../Conjectures/BookProblems/RealParaDowker.lean#L616)。[`feasible_iff_wins`](../Paper/Feasibility.lean#L107) 证明这一递归与原档案中的策略定义双向等价。反向证明的关键是先固定当前选择，使它无法预知本步的 $L$。

## 从共同支撑到不可数仿紧

1. [式 (2) 的纤维](../Paper/Local.lean#L24) 全部位于 $[0,3]\setminus\mathbb Q$，两两不交，并与每个正测度 Borel 集相交。[区间端点处的两个迹](../Paper/Local.lean#L72) 因此相同。
2. [闭包规则](../Paper/Selection.lean#L50) 将原档案的可数闭包接到论文的反射引理上。反射只用前两条规则。第三条规则在[选取代表](../Paper/Transfer.lean#L46)时用于将符号模式对应的列集纳入闭包。
3. 令 $\mu$ 为限制在 $[0,3]$ 的 Lebesgue 测度。例外集 $D$ 的测度至多为 2。[`supportMass`](../Paper/Support.lean#L23) 证明 $C=\operatorname{supp}(\mu|_{D^c})$ 满足 $\mu(C)\geq1$。[`scenario`](../Paper/Support.lean#L96) 将这个下界和同时选定的代表、接收列放在同一个构造中。
4. [纤维在支撑上稠密](../Paper/Support.lean#L62)。结合层间传递与局部常值性，得到[式 (12)](../Paper/Transfer.lean#L126)。在最后阶段，先对遗漏的标签取实数轴中的闭包，再证明[相邻闭包之差为零测集](../Paper/Transfer.lean#L149)。这样无需假定纤维可测。
5. [向下归纳](../Paper/Transfer.lean#L165)后，在[第零层](../Paper/Transfer.lean#L183)取得同时属于所有开扩张的点。对于[闭尾集](../Paper.lean#L57)，这就给出[式 (1)](../Paper.lean#L68)。其补集构成的可数开覆盖[没有点有限的开加细](../Supplement.lean#L93)，从而[排除可数仿紧性](../Paper.lean#L79)。

## 验证范围

[`Dowker.Paper.joint`](../Paper.lean#L101) 用开覆盖完成证明。[`Dowker.one_space`](../Dowker.lean#L12) 从原始联合定理的乘积结论出发。两条路径共用原有的分层构造、正规性与开加细证明。对于正规空间，[一般乘积判据](../Conjectures/BookProblems/Watson39.lean#L231)与不可数仿紧等价，详见 [Atsuji 的推论 1](https://dml.cz/manakin/bitstream/handle/10338.dmlcz/700626/Toposym_04-1976-2_8.pdf#page=3)及 [Dowker 的定理](https://doi.org/10.4153/CJM-1951-026-2)。

表中逐条核对的是数学命题。Lean 可以共用更一般的引理，也可以只调用某条引理所需的部分。例如引理 2.1 的完整陈述在本仓库单独证明，原构造中 [`Patch`](../Conjectures/BookProblems/RealParaDowker.lean#L102) 的接口只要求 $U\subseteq V$ 和 $U\subseteq F$ 等后续所需性质。引理 3.5 对应的[通用选择定理](../Conjectures/BookProblems/RealParaDowker.lean#L1161)还能同时处理一族更广的要求。形式化检查不对自然语言、历史归属或文献首创性作保证。

英文终稿中指向本仓库的四个链接均固定到 [`90450c46`](https://github.com/CARL-JOSEPH-LEE/dowker-spaces/tree/90450c46ea960b17e85f564ebf727fd0f4b87ae4)。该版本包含上表九条结论的 Lean 证明，其中主定理可分别通过开覆盖和乘积判据两条路径证明。四份 Goldbach 证明的原始提交和校验方式见[来源索引](sources.md)。

## 本地复核

在仓库根目录运行以下命令。`lake build` 默认编译 `Dowker` 和 `Paper` 两个入口。[`Audit.lean`](../Audit.lean) 按论文编号列出九条正式结论，并检查原证明和辅助声明。

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Audit.lean
~~~

若只想在 Lean 中查看证明的精确命题，可以使用以下代码。

~~~lean
import Paper

#check Dowker.Paper.joint
#check Dowker.Paper.feasible_iff_wins
#check Dowker.Paper.transfer
#print axioms Dowker.Paper.joint
~~~
