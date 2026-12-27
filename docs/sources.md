# Source provenance

These four Lean files reproduce the public Goldbach versions byte for byte. Each link targets a specific commit. Run `sha256sum -c SHA256SUMS` from the repository root to verify the local copies.

* [BookProblem492](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7a2ec2216dee6f3e1b0d0686a219c99d9b5e7a4e/lean/Conjectures/BookProblems/BookProblem492.lean) · [PR 14924](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/14924) · [Goldbach task](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-book-problem-492)
* [BookProblem502](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/22c87e8d4dd7bde2d311e0e6772d4273780c3b0f/lean/Conjectures/BookProblems/BookProblem502.lean) · [PR 14931](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/14931) · [Goldbach task](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-book-problem-502)
* [RealParaDowker](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7a7204268e7b1f46e561cf1190009a04950f5ab1/lean/Conjectures/BookProblems/RealParaDowker.lean) · [PR 14950](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/14950) · [Goldbach task](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-real-para-dowker)
* [Watson39](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/12cd7368f0734711c695017f1045292557776cf0/lean/Conjectures/BookProblems/Watson39.lean) · [PR 15021](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15021) · [Goldbach task](https://www.goldbach.tech/problems/book-problems/?lemma=L-book-problems-watson-39)

[Dowker.one_space](../Dowker.lean) is a corollary assembled for this repository. It applies the product theorem in Watson39 to the witness produced by RealParaDowker. It has no separate Goldbach submission.

See the source headers and [NOTICE](../NOTICE) for attributions. The English manuscript presents the joint argument. The Chinese notes and talk outline it. The talk uses an AI-generated illustration of the layers. A line through the layers symbolizes transfer between neighborhoods, not a repeated label.
