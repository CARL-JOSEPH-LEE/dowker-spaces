# One Dowker space, three answers

**Yes** to Problems **492** and **502** of *Open Problems in Topology II*. **No** to **Watson's Problem 39**. A single space gives all three answers in ZFC.

[中文讲义 PDF](docs/dowker.zh.pdf) · [中文报告 PowerPoint](https://github.com/CARL-JOSEPH-LEE/dowker-spaces/raw/refs/heads/main/docs/seminar.zh.pptx) · [Detailed construction](docs/construction.md) · [Lean theorem](Dowker.lean) · [Public proof records](docs/sources.md)

[![一个 Dowker 空间回答三个经典问题。点击阅读中文讲义。](docs/cover.jpg)](docs/dowker.zh.pdf)

## The joint theorem

There exists a normal $T_1$ space $X$ of cardinality $2^{\aleph_0}$ admitting a **continuous injection into the real line**. Every open cover of $X$ admits a **locally countable open refinement**. Yet $X\times[0,1]$ **fails to be normal**.

In fact the *same* $X$ has a nonnormal product with every $T_1$ space containing a countable nonclosed subset. Even the convergent sequence $\{0\}\cup\{1/n:n\ge 1\}$ works as the second factor. The [short Lean proof](Dowker.lean) combines the joint construction with the classical product criterion.

| Question | Answer | Formal proof |
|---|---|---|
| [492](https://topologybyexample.com/problems/tbe-op-0556.html) · Does a submetrizable Dowker space exist in ZFC? | **Yes.** A continuous real injection gives a coarser metric topology. | [BookProblem492](Conjectures/BookProblems/BookProblem492.lean#L867) |
| [502, also Watson 40](https://topologybyexample.com/problems/tbe-op-0379.html) · Can a Dowker space be para-Lindelöf? | **Yes.** Every open cover has an open refinement meeting only countably many members near each point. | [BookProblem502](Conjectures/BookProblems/BookProblem502.lean#L1558) |
| [Watson 39](https://topologybyexample.com/problems/tbe-op-0102.html) · Is every regular para-Lindelöf $T_1$ space countably paracompact? | **No.** The example is even normal. Countable paracompactness would force normality of the interval product. | [Watson39](Conjectures/BookProblems/Watson39.lean#L257) |
| Joint strengthening · Can one space witness both existence results? | **Yes**, with cardinality exactly the continuum. | [RealParaDowker](Conjectures/BookProblems/RealParaDowker.lean#L1944) |

The answer to Watson 39 follows already from the example for 502. The joint theorem adds the real injection to the covering property.

## What changes in the joint construction?

In Balogh's layered approach, one needs enough contact between successive heights to destroy normality of the product. Giving every point a distinct real label constrains which contacts are possible. A second constraint comes from open covers. A countable list of covering indices that works near one label may fail elsewhere in the same fiber.

The construction lets that list vary **locally constantly**. For a fiber $A$ of irrational labels and rational endpoints $r<s$,

$$
A\cap(r,s)=A\cap[r,s].
$$

This gives a relatively clopen region on which a list can safely be used. The proof coordinates the exceptional regions across heights and keeps a common support of positive measure. The last step finds a point in every open enlargement of the closed tails, even though the tails themselves have empty intersection.

Read the [construction](docs/construction.md) or jump to [the switch](Conjectures/BookProblems/RealParaDowker.lean#L287), [the common support](Conjectures/BookProblems/RealParaDowker.lean#L1253), [the tail argument](Conjectures/BookProblems/RealParaDowker.lean#L1490) and [the open refinement](Conjectures/BookProblems/RealParaDowker.lean#L1890).

## What would Balogh's stronger question require?

[Balogh 6(1)](https://topologybyexample.com/problems/tbe-op-0539.html) asks for a **collectionwise normal** para-Lindelöf Dowker space. Our example supplies the covering and Dowker properties. In any para-Lindelöf space, a discrete family of closed sets has a **locally countable** open expansion. We include a [Lean proof of this elementary consequence](Expansion.lean).

To see the distinction, refine a cover by neighborhoods each meeting at most one closed set. Group the refining members according to the closed set they meet. Each group gives an open neighborhood, but distinct groups may overlap. Simultaneous **pairwise disjoint** open neighborhoods for arbitrary discrete closed families would be needed to settle Balogh 6(1). We do not claim that step.

## Reproduce the Lean checks

Install [elan](https://github.com/leanprover/elan). The repository pins Lean 4.36.0 and Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The imports require no Goldbach account or checkout.

```sh
git clone https://github.com/CARL-JOSEPH-LEE/dowker-spaces.git
cd dowker-spaces
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the dependencies of all six declarations. Each reports only `propext`, `Classical.choice` and `Quot.sound`. The four original modules retain their source headers and legacy import style. Lean may suggest adding a module header.

## Sources and credit

- [Watson, *Problems I wish I could Solve*](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1990/opit.pdf#page=56), §7, pp. 52–53 (1990). Chapter questions 39 and 40 are volume questions 107 and 108.
- [Szeptycki, *Small Dowker spaces*](https://doi.org/10.1016/B978-044452208-5/50027-2), Chapter 27 (2007). Questions 6 and 16 correspond to 492 and 502. The latter is attributed to Tall and Watson.
- [Dowker, *On countably paracompact spaces*](https://doi.org/10.4153/CJM-1951-026-2) (1951), [Atsuji on products](https://dml.cz/manakin/handle/10338.dmlcz/700626), and [Balogh, *A small Dowker space in ZFC*](https://doi.org/10.1090/S0002-9939-96-03610-6) (1996).
- [Formal Conjectures, Chapter 27](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter27.lean) and [Topology by Example, BaloghLayers](https://topologybyexample.com/lean/Spaces/BaloghLayers.html). See [NOTICE](NOTICE) and the individual Lean headers.

DJ Carl (@CARL-JOSEPH-LEE), with Codex assistance in research, formalization and exposition. The four archived proofs were merged into [Goldbach Proofs](docs/sources.md). The two additional declarations are explanatory corollaries. Lean checks the stated propositions. We make no claim of publication priority or journal peer review.

[中文讲义源文件](docs/dowker.zh.tex) uses XeLaTeX with SimSun, SimHei and Microsoft YaHei. The [slides](docs/seminar.zh.pptx) include Chinese speaker notes and sources. The cover is a conceptual illustration.
