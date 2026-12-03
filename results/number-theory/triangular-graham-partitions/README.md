# Triangular Graham partitions beyond the last exception

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

**644 is the last exception.** Every integer from 645 onward can be written as a sum of triangular numbers so that the reciprocals of their indices add to exactly one. Repetitions are allowed. At 680, for example, the indices are 24, 16, 16, 12, 4, 4 and 4. [Kim’s original table](https://github.com/math-bkim/tri_GP_finder/blob/master/Tri_GP_Table.csv)

[Proof (PDF)](triangular-graham-partitions.pdf) · [LaTeX](triangular-graham-partitions.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

Byungchan Kim used reinforcement learning and a genetic algorithm to find examples and proposed the threshold in Conjecture 1. The manuscript was submitted in 2020 and accepted in 2021. [Original paper](https://hrj.episciences.org/7434)

The proof keeps eight marked indices in reserve. Replacing an index $k$ by two copies of $2k$, or three copies of $3k$, leaves its reciprocal contribution unchanged. Making these choices across a whole interval of known weights produces a larger interval with doubled marked indices. Successive intervals overlap and extend to infinity. The companion program checks the finite starting interval and independently excludes 644.

There are enough different representations that the logarithm of their number grows on the order of the cube root of the target integer. This also addresses Kim’s question about the growth rate. The lower bound uses dense Egyptian fractions. The May 2026 solution of Erdős Problem 283 already establishes existence above an unspecified threshold, even with distinct indices. The exact cutoff for Kim’s convention, the short construction and the count are the contributions here. [Martin’s theorem](https://arxiv.org/abs/math/9804045) · [Prior proof and Lean formalization](https://github.com/Shashi456/erdos-formalizations/tree/286f856aa3fc08957b80950fd18a45aab8d045ea/Erdos/P283)

The manuscript also gives a general quantitative theorem. For a fixed positive rational reciprocal sum and an admissible polynomial of degree $d$, repetitions allowed, every sufficiently large weight has a representation with $O(\log n)$ indices. Counting representations of all lengths gives $\exp(\Theta(n^{1/(d+1)}))$.

**Significance estimate 72/100.** The proof establishes the full published conjecture and gives matching upper and lower bounds on the growth exponent. Its scope is a specific partition model. A priority search found no earlier proof. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/TriangularGrahamCutoff.lean). Independent mathematical review and priority confirmation are pending.
